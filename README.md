# rattle-it

**Give it a Python function. Get a [Rattle](https://github.com/anthropics/rattle) port whose contract is the whole function.**

> [!WARNING]
> Early work. Rattle has proved all 10 ports of [`examples/`](examples) that rattle-it writes, for every input: see [what is proved](#what-is-proved). That a model means what the Python does is tested, not proved. Unofficial, and not affiliated with Anthropic.

A proof is only as good as its contract. This contract for `x // y` can be proved, and a port that always returns 0 meets it:

```
ensures { result ≤ x }
```

rattle-it doesn't guess properties. It reads the source and writes down what the function computes, as mathematics, so only the right answer meets the contract:

```
ensures { result ≡ specs.div_model x y }
```

## Try it

It needs Python 3.11 and has no dependencies. `rustc` is optional.

```sh
pip install .
rattle-it scan examples/everyday.py
rattle-it port examples/everyday.py::adler32
```

From this loop

```python
def adler32(data: bytes) -> int:
    a = 1
    b = 0
    for byte in data:
        a = (a + byte) % MOD_ADLER
        b = (b + a) % MOD_ADLER
    return (b << 16) | a
```

it writes the model (`specs/Lib.antt`), the port (`src/lib.rt`), the loop's invariant (`proofs/Invariants.antt`), the Bazel files, and `evidence.json`. The [result](examples/adler32_rt) is in this repository.

```antt
adler32_loop a b [] = bit_or (b * 65536) a
adler32_loop a b (byte ∷ rest) = adler32_loop ((a + byte) % 65521) ((b + ((a + byte) % 65521)) % 65521) rest
```

The model takes one step where the loop takes one turn. So the invariant, "what is left to compute hasn't changed", is kept by unfolding the model once, with no induction.

## What is checked

| Claim | How | Covers |
|---|---|---|
| model = original | Both run on the same inputs | Every input if there are at most 65,536, else a sample |
| the model's text = original | AnTT's kernel computes the answers, and has to refuse a wrong one | Up to 60 inputs |
| port = original | `rustc` compiles the port's body with overflow checks | The same inputs as the first |
| **port = model** | **Rattle's proof** | **Every input. `port` doesn't run it; [the workflow](.github/workflows/proofs.yml) does.** |

Python has no formal semantics here, so "model = original" is always a test, unless the inputs are few enough to try them all.

To use AnTT, build it from Rattle's repository (`cargo build --release -p antt`, about 15 minutes) and pass `--antt PATH/target/release/antt`. With `--antt-volume NAME`, it runs in Docker from a volume that holds the checkout as `rattle/`.

## What is proved

On 2026-12-24, the real Rattle compiler checked the ports as rattle-it wrote them, with no proof added by hand.

| Function | Rattle's answer |
|---|---|
| `clamp` | [proved](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51537758528) |
| `is_leap`, `days_in_month`, `distance` | [proved](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51539039039) |
| `count_above`, `average`, `luhn_valid`, `adler32`, each with a loop | [proved](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51539039039) |
| `fnv1a`, with a loop | [proved](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51565996027), with [a lemma](src/rattle_it/emit.py) that rattle-it writes: `h ^ byte` stays below 2^32 |
| `bsd_checksum`, with a loop | [proved](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51565996027), with such a lemma for its `\|`; [without it](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51564741446), Rattle couldn't |

`count_above`, `average` and `luhn_valid` are proved for lists of up to 4,294,967,295 items, a limit that their contracts state.

Each proved port was then given a bug that shows only on a rare input, such as a list of exactly 4,099 items, and Rattle refused it. The compiler is an unofficial build, pinned by its hash: [`ci/install-rattle.sh`](ci/install-rattle.sh) says where it comes from.

## What it can port

Functions over `u8` to `u64`, `bool`, `bytes` and lists of those integers, with `if`, `min`, `max`, `len`, arithmetic, bit operations, and one `for x in xs` loop. A plain `int` counts as `u32`, unless you pass `--int` or `--types x=u8`.

It refuses the rest and says why:

```text
no   div     line 31: `y` may be 0 here, where Python raises; check it first, or state it with --requires "y != 0"
no   change  line 91: `paid - price` may be negative; compare the two sides first, or state it with --requires "price <= paid"
```

Python's integers never overflow and Rattle's words do. An analysis of ranges picks a word that every step fits in, or refuses. If a total grows with the list, the contract gets a limit on the length, and the report shows it.

Not yet: `while`, `return` in a loop, nested loops, negative numbers, strings, floats, classes.

## Safety

`port` runs the file that you give it, as importing it would. Only use it on code that you trust. Rattle itself is a research preview with [known holes](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).

## Tests

```sh
PYTHONPATH=src:tests python -m unittest discover tests
```

The fuzz test writes random functions and compares the original, the model and the port. Set `RATTLE_IT_ANTT_VOLUME` or `RATTLE_IT_ANTT` to include AnTT, and `RATTLE_IT_SEED` for other functions.

The research behind this is in [docs/ARASTIRMA.md](docs/ARASTIRMA.md) (Turkish).

## License

[MIT](LICENSE). Rattle itself, which this repository doesn't contain, is under the Apache License 2.0.
