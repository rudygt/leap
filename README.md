# leap

Leap is a Lean 4 toolchain written in Rust. Run `leap build` in an existing Lake project without changing its `lean-toolchain` or replacing your Lean installation.

## Install

The preview runs on **Linux x86-64 with AVX2**. You need `curl`, `tar`, `sha256sum`, `git`, `cc`, `nm` and `flock`, but not Lean, elan or Rust.

```sh
curl -fsSL https://leap.mitscha-baude.at/install.sh | sh
```

Open a new terminal, or run `export PATH="$HOME/.leap/bin:$PATH"` in your current Bash or Zsh session. From the directory containing your project's lakefile, run:

```sh
leap toolchain list
leap build
```

Leap selects the version in `lean-toolchain` and downloads the matching toolchain if needed. Check [published Lean versions](https://leap.mitscha-baude.at/versions.txt) before building. Already installed? Run `leap update`.

[Installation and troubleshooting](https://leap.mitscha-baude.at/#install) · [Editor setup](https://leap.mitscha-baude.at/#editor) · [Release notes](https://leap.mitscha-baude.at/CHANGELOG.md)

## Goals

1. **Fast building and checking.** Individual users and agents build Lean and verify Lean proofs much faster than currently possible, especially during ongoing development.
2. **Zero-knowledge proofs in Lean.** Prove properties of closed-source software to the outside world: the statement is Lean, the proof is hidden and replaced by a zk proof that anyone can check cheaply.
3. **Scaling Lean for end-to-end software verification.** Toward verification at the assembly level and formally verified compilers.
4. **Developer tooling and agent skills.** "Bun, but for Lean": a formatter, fast package and build tooling, skills that make agents better at Lean.
5. **The formal theory of Lean itself.** Beyond formalized kernels: an end-to-end formalized Lean compiler.
6. **Formal verification beyond Lean.** Bring formal verification to a wider set of languages and ecosystems.

## Layout

| directory | what |
| --- | --- |
| [`refs/`](refs) | one page per paper, project or system: what it claims, what we verified, what it means for leap |
| [`ideas/`](ideas) | one page per idea: which goals it serves, how it could work, open questions |
| [`discussion/`](discussion) | repository-local threads for proposal feedback and experiment coordination |
| [`bench/`](bench) | shared real-world workloads and the measurements every speed claim is judged against |
| [`protos/`](protos) | prototypes, each ending in a measured result or a recorded dead end |
| [`kernel/`](kernel) | leap-kernel, a fast Lean kernel in Rust |
| [`typescript/`](typescript) | TypeScript in Lean: a reference semantics for JavaScript, models for proofs, and a frontend that imports `.ts` modules |

## Related repositories

- [zksecurity/dean-monorepo](https://github.com/zksecurity/dean-monorepo): content-addressed declarations, the declaration cache, attested bases and citation, as comparator hooks.
- [zksecurity/lean-verifier](https://github.com/zksecurity/lean-verifier): the hosted verification service that runs dean in production.
- [zksecurity/aria-grants](https://github.com/zksecurity/aria-grants): the dean grant pitch, `dean.md`.
