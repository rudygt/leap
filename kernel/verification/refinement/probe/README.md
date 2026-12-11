# Probe

Standalone Lean library (`Probe.*`) of examples over the extracted kernel. The release build does not import it.

## Modules

- `Probe.Unwind`: examples that exercise the `peel` tactic of `Layered.Check.Unwind` on extracted kernel loops.

## Building

```bash
lake build Probe.Unwind
```
