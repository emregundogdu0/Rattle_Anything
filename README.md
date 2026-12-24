# rattle-it

**Give it a Python function. Get a [Rattle](https://github.com/anthropics/rattle) port whose contract is the whole function.**

> [!WARNING]
> Early work. Rattle has proved all 16 ports of [`examples/`](examples) that rattle-it writes, for every input that their contracts allow: see [what is proved](#what-is-proved). That a model means what the Python does is tested, not proved. Unofficial, and not affiliated with Anthropic.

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

## Prove your own functions on GitHub

Rattle's compiler runs on x86-64 Linux only, and building it takes hours. This action brings a built one, so there is nothing to install:

```yaml
name: Rattle
on: push
permissions:
  contents: read
jobs:
  prove:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: emregundogdu0/Rattle_Anything@main
        with:
          functions: |
            src/price.py::discount --requires "percent <= 100"
            src/price.py::basket --types prices=list[u16]
```

Each line names a function, with any options of `rattle-it port` after it. The job fails unless Rattle proves them all, and its page shows each contract, what was tested, and what Rattle left open. The step's `ports` output is a folder with the ports and their proofs.

- **Time:** about 7 minutes at first, for Rattle's own library. That is then kept in your repository's cache, at 800 MB, and a run with one function takes about 1.5 minutes.
- **Trust:** the compiler is an unofficial build, pinned by its hash. [`ci/install-rattle.sh`](ci/install-rattle.sh) says who built it and downloads it from their release. `@main` can change, so name a commit instead if that matters to you.
- **Your code runs,** as in a test: the function's file is loaded to compare the port with it. Install what it imports first.

With Rattle built on your own machine, `rattle-it prove` does the same.

## What is checked

| Claim | How | Covers |
|---|---|---|
| model = original | Both run on the same inputs | Every input if there are at most 65,536, else a sample |
| the model's text = original | AnTT's kernel computes the answers, and has to refuse a wrong one | Up to 60 inputs |
| port = original | `rustc` compiles the port's body with overflow checks | The same inputs as the first |
| **port = model** | **Rattle's proof** | **Every input that the contract allows. `port` doesn't run it; `prove` and [the action](#prove-your-own-functions-on-github) do.** |

Python has no formal semantics here, so "model = original" is always a test, unless the inputs are few enough to try them all.

To use AnTT, build it from Rattle's repository (`cargo build --release -p antt`, about 15 minutes) and pass `--antt PATH/target/release/antt`. With `--antt-volume NAME`, it runs in Docker from a volume that holds the checkout as `rattle/`.

## What is proved

On 2026-12-24, [the real Rattle compiler checked these ports](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51578130265) as rattle-it wrote them, with no proof added by hand:

- without a loop: `clamp`, `is_leap`, `days_in_month`, `distance`, and `div` for `y != 0`
- with a `for` loop: `count_above`, `average`, `luhn_valid`, `adler32`, `fnv1a`, `bsd_checksum`
- with a `while` loop, which Rattle also proves to end: `gcd`, `digit_sum`, `count_ones`, `mod_pow`, `square_root`

`count_above`, `average` and `luhn_valid` are proved for lists of up to 4,294,967,295 items, a limit that their contracts state. For `fnv1a` and `bsd_checksum`, rattle-it also writes [a lemma](src/rattle_it/emit.py) on how large a `^` or `|` can get. [Without it](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51564741446), Rattle couldn't prove them.

Not every port that rattle-it writes can be proved. Of [16 random functions with a `while`](https://github.com/emregundogdu0/Rattle_Anything/actions/runs/51577449214), Rattle proved 14. For the other two, the report names the goal that it left open.

A yes from a compiler that accepts everything would mean nothing. So each port is then given a wrong answer for one input, and Rattle has to refuse it.

## What it can port

Functions over `u8` to `u64`, `bool`, `bytes` and lists of those integers, with `if`, `min`, `max`, `len`, arithmetic, bit operations, and one loop: `for x in xs` or `while`. A plain `int` counts as `u32`, unless you pass `--int` or `--types x=u8`.

A `while` has to end, and rattle-it looks for the reason. Its condition alone has to make a number fall in each turn: a variable, as `b` in `while b: a, b = b, a % b`, the sum of two, or the gap between two sides of a `<` or `<=`. Rattle then proves that it falls. The model of that loop is two equations, which are proved with it:

```antt
gcd_loop a b ≡ gcd_loop b (a % b)    -- while b isn't 0
gcd_loop a b ≡ a                     -- once it is
```

It refuses the rest and says why:

```text
no   div     line 31: `y` may be 0 here, where Python raises; check it first, or state it with --requires "y != 0"
no   change  line 91: `paid - price` may be negative; compare the two sides first, or state it with --requires "price <= paid"
```

Python's integers never overflow and Rattle's words do. An analysis of ranges picks a word that every step fits in, or refuses. If a total grows with the list, the contract gets a limit on the length, and the report shows it.

Not yet: `return` or `break` in a loop, nested loops, a `while` whose end takes more than its condition to see, negative numbers, strings, floats, classes.

## Safety

`port` runs the file that you give it, as importing it would. Only use it on code that you trust. Rattle itself is a research preview with [known holes](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).

## Tests

```sh
PYTHONPATH=src:tests python -m unittest discover tests
```

The fuzz test writes random functions and compares the original, the model and the port. Set `RATTLE_IT_ANTT_VOLUME` or `RATTLE_IT_ANTT` to include AnTT, and `RATTLE_IT_SEED` for other functions.

The research behind this is in [docs/ARASTIRMA.md](docs/ARASTIRMA.md) (Turkish).

## License

rattle-it is under the [MIT License](LICENSE). This repository contains neither [Rattle](https://github.com/anthropics/rattle) nor its compiler. The action downloads both, and Bazel. All three are under the Apache License 2.0: Rattle by Anthropic, Bazel by its authors, and [the compiler's build](https://github.com/spenservalerga/Rattle-Anything) by its author.
