"""Check the signed mapping of arm-dependent borrow candidates."""

from pathlib import Path
import tomllib

from run_contracts import inspect_declarations


HERE = Path(__file__).resolve().parent
MISSING_DECLARATION = {"missing", "not-theorem"}


def callee_reachable(bodies, caller, target):
    pending = list(bodies[caller].calls)
    seen = {caller}
    while pending:
        callee = pending.pop()
        if callee == target:
            return True
        if callee not in seen:
            seen.add(callee)
            pending.extend(bodies[callee].calls - seen)
    return False


def reachable_without(roots, bodies, cut):
    seen = {cut}
    pending = list(roots - seen)
    while pending:
        body = pending.pop()
        if body not in seen:
            seen.add(body)
            pending.extend(bodies[body].calls - seen)
    return seen - {cut}


def check_borrow_mapping(roots, bodies, sites, candidates, proved, canonical):
    mapping = tomllib.loads((HERE / "transfer_borrows.toml").read_text())
    entries = mapping["borrows"]
    roles = ("specification", "bridge", "consumer", "consumer_bridge")
    declarations = {entry[role] for entry in entries.values() for role in roles if role in entry}
    checks = inspect_declarations(mapping["modules"], declarations)
    consumer_bodies = {entry["consumer_body"] for entry in entries.values()}
    after_cut = {
        body: reachable_without(roots, bodies, body)
        for body in consumer_bodies & bodies.keys()
    }
    status_by_body = {}

    def has_run(name, body):
        return body in {canonical(raw) for raw, _ in checks[name][2]}

    def role_callbacks(role_names):
        found = []
        seen = set()
        for role, name in role_names:
            if not name or checks[name][0] in MISSING_DECLARATION:
                continue
            for raw, mode in checks[name][3]:
                item = (role, canonical(raw), mode)
                if item not in seen:
                    seen.add(item)
                    found.append(item)
        return found

    for body, entry in sorted(entries.items()):
        row = entry["row"]
        boundary = entry.get("boundary")
        specification, consumer = entry["specification"], entry["consumer"]
        consumer_body = entry["consumer_body"]
        bridge = entry.get("bridge")
        run = bridge or specification
        status = "recorded"
        if body not in candidates or "arcGetMut" not in sites[body] or body in proved:
            status = "stale-candidate"
        elif row not in {3, 4}:
            status = "invalid-row"
        elif consumer_body not in after_cut or body == consumer_body:
            status = "invalid-consumer-body"
        elif body in after_cut[consumer_body]:
            status = "consumer-bypass"
        elif boundary:
            origin = entries.get(boundary)
            if (boundary == body or not origin or origin.get("boundary") or origin["row"] != row
                    or origin["consumer_body"] != consumer_body
                    or boundary not in candidates or "arcGetMut" not in bodies[boundary].sites
                    or not callee_reachable(bodies, body, boundary)):
                status = "invalid-boundary"
        elif "arcGetMut" not in bodies[body].sites:
            status = "missing-boundary"

        if status == "recorded":
            leaf = [name for name in (specification, bridge) if name]
            if any(checks[name][0] in MISSING_DECLARATION for name in (*leaf, consumer)):
                status = "missing-declaration"
            elif any(checks[name][0] != "checked" for name in leaf):
                status = "open-leaf"
            elif not has_run(run, body):
                status = "run-mismatch"
        status_by_body[body] = status

    accepted = {}
    invalid = set()
    closed = 0

    for body, entry in sorted(entries.items()):
        row = entry["row"]
        boundary = entry.get("boundary")
        specification, consumer = entry["specification"], entry["consumer"]
        consumer_body = entry["consumer_body"]
        bridge = entry.get("bridge")
        consumer_bridge = entry.get("consumer_bridge")
        status = status_by_body[body]
        if status == "recorded" and boundary and status_by_body[boundary] != "recorded":
            status = "invalid-boundary"
        if status == "recorded":
            accepted[body] = entry
        else:
            invalid.add(body)
        consumer_bridge_status = checks[consumer_bridge][0] if consumer_bridge else ""
        callbacks = role_callbacks((
            ("specification", specification),
            ("bridge", bridge),
            ("consumer", consumer),
            ("consumer_bridge", consumer_bridge),
        ))
        if has_run(consumer, consumer_body):
            consumer_run = "callback" if callbacks else "direct"
        elif not consumer_bridge or consumer_bridge_status in MISSING_DECLARATION:
            consumer_run = "missing-bridge"
        elif has_run(consumer_bridge, consumer_body):
            consumer_run = "callback" if callbacks else "bridge"
        else:
            consumer_run = "run-mismatch"
        consumer_closed = (
            status == "recorded" and checks[consumer][0] == "checked"
            and not callbacks
            and (consumer_run == "direct" or
                 (consumer_run == "bridge" and consumer_bridge_status == "checked"))
        )
        closed += consumer_closed
        consumer_status = "closed" if consumer_closed else "open" if status == "recorded" else "invalid"
        callback_text = ",".join(f"{role}:{cb_body}({mode})" for role, cb_body, mode in callbacks)
        print("BORROW_RECORD", body, status, row, boundary or "", specification, checks[specification][0],
              bridge or "", checks[bridge][0] if bridge else "", consumer, checks[consumer][0],
              consumer_body, consumer_bridge or "", consumer_bridge_status, consumer_run, consumer_status,
              callback_text, sep="\t")
    print("SUMMARY", "borrow_consumers_closed", closed, len(accepted), sep="\t")
    return accepted, invalid
