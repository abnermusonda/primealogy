# Primealogy: The prime family tree

An interactive picture of the primes as one family tree. Every prime p > 2 hangs from the
largest prime factor of p − 1, so every prime traces back to 2. Plain HTML, CSS and
JavaScript: no build step, no libraries, no server code.

## What's in the folder

| File | Purpose |
| --- | --- |
| `index.html` | The page |
| `app.js` | Sieve, tree, radial layout, drawing, controls |
| `sieve-worker.js` | Web worker that counts primes in one block, for limits past the tree |
| `primes-reference.json` | Exact prime counts and the largest prime at fixed points, so counting needn't start at 2 |
| `tools/build-prime-reference.mjs` | Regenerates that table; not needed on the site |
| `styles.css` | Dark navy and gold theme, with a light theme |
| `favicon.svg` | Tab icon |
| `react/Primealogy.jsx` | Optional React wrapper that embeds the page in an iframe |

## Deploy on a Vite + React site (Azure Static Web Apps)

1. Copy the whole `primealogy` folder into your project's `public/` folder, so you have
   `public/primealogy/index.html`.
2. Build and push as usual. Vite copies `public/` into `dist/` untouched, and the page goes live at
   `https://<your-domain>/primealogy/`.
3. If `staticwebapp.config.json` has a `navigationFallback` that rewrites to `/index.html`, add the folder
   to its `exclude` list so Azure serves the files directly:

   ```json
   "navigationFallback": {
     "rewrite": "/index.html",
     "exclude": ["/primealogy/*", "/assets/*"]
   }
   ```

4. Link to it from your navigation or a blog post. You can also embed it inside a React page with
   `react/Primealogy.jsx`: copy it into `src/components/` and render `<Primealogy />`.

## Deploy anywhere else

Upload the folder to any static host (Azure Storage static website, GitHub Pages, Netlify, S3) and open
`index.html`. To try it locally, run `python3 -m http.server` inside the folder and visit
`http://localhost:8000`.

## Privacy and consent

The page sends nothing anywhere. Its only outside request is for two web fonts from Google Fonts, so on the
first visit a dialog asks before loading them; “Continue with system fonts” keeps everything working with the
fonts already on the device. The choice and the color theme are the only things saved in browser storage, and
the “Privacy & data” button under the controls reopens the dialog to change or withdraw the choice. Counting
past 10,000,000 uses most of the CPU, and only starts when a visitor presses Go.

## URL options

| Option | Example | Effect |
| --- | --- | --- |
| `embed=1` | `index.html?embed=1` | Hides the title and notes, for iframes |
| `theme` | `?theme=light` | Forces `dark` or `light` (default follows the visitor's setting) |
| `max` | `#max=100000` | Upper limit, up to 1223334444555554444333221. Limits past the tree show a prompt; counting only starts when a visitor presses Go |
| `n` | `#n=16` | Older form of `max`: the limit as a power of two, from 2 to 20 |
| `p` | `#n=13&p=2879` | Opens with that prime selected; the hash updates as visitors tap. A non-prime such as `#p=100` highlights the closest prime on each side |
| `root` | `#root=2` | Highlights only the primes that hang directly from that prime and dims the rest. `root=2` gives the Fermat primes. Ignored unless it's a prime in the current range. The "Only primes hanging directly from 2" checkbox turns `root=2` on and off |
| `rings` | `#max=8192&rings=value` | Makes the radius of each generation's ring proportional to its largest prime, instead of placing it on the tree's log scale. It changes the picture only with `scale=log`, since on the default value scale the rings already sit there. The "Size generation rings by largest prime" checkbox turns it on and off |
| `scale` | `#max=8192&scale=log` | By default each prime sits at a distance from the center proportional to the prime itself, so a prime twice as large sits twice as far out, and the circles under the tree mark round numbers. `scale=log` places it by the log of the prime instead, which spreads the small primes out and crowds the large ones toward the outer rings, with circles at powers of two. The "Space the primes by their value, not its log" checkbox, on by default, switches between them |
| `height` | `#max=8192&height=size` | Raises each prime by its own size, on the same scale as its distance from the center, instead of stacking the generations in layers. On the default value scale height and distance both grow with the prime, so every prime sits on one cone opening upward from 2, and color alone shows the generation. The rings follow the cone and the layer rims are hidden. Nearly every prime is then a corner of the solid, so `solid` is built from at most the first 10,000 primes, and the note under its checkbox says so. The "Raise each prime by its size, not its generation" checkbox turns it on and off |
| `angle` | `#max=100000&angle=radians` | Sets what decides each prime's angle around the center. `family`, the default, gives each prime a slice of its parent's wedge sized by how many primes descend from it. `value` keeps each family in its parent's wedge but places each child by its own size, on the same scale as the distance. With `angle=value`, `wedges=family` sizes each child's wedge by its family instead, as in the default layout, and places each child in its parent's wedge by the log of its value, so the big families keep their room and small siblings spread out; the checkbox under the menu sets it. `radians` turns each prime p radians from the top, the polar prime spiral: with the value spacing the primes line up in 20 spiral arms (mod 44) and, at larger limits, 280 rays (mod 710). `mod` puts each prime on the spoke of its remainder mod m, with `mod=` setting m (4, 6, 8, 10, 12, 16, 30, 32, 44, 64 or 210; default 10). The two modes that spread families around the circle turn the feathers off. The "Angle around the center" menu sets it |
| `gen` | `#max=8192&gen=3,4` | Shows only those generations and hides the rest. The color key does the same: tap colors to add or remove them, or tap All to reset |
| `lines` | `#max=8192&lines=1` | Replaces the edges with one line through every prime in ascending order, 2 → 3 → 5 → 7 → 11 → …, up to the largest prime in the range. Each step is colored by the generation it lands in. The rings and their labels are hidden while it's on. The "Join all the primes in order" checkbox turns it on and off |
| `path` | `#max=8192&lines=1&path=1&p=2879` | With `lines=1` and a prime selected, lights the line in order from 2 up to that prime, each step in the color of the generation it lands in, and adds to the panel how many steps that takes and how many of them change generation. The "Highlight the line from 2 to the selected prime" checkbox, which appears under the line toggle once a prime is selected, turns it on and off |
| `planes` | `#max=8192&lines=1&planes=1` | With `lines=1`, shades the triangle made by every three primes in a row on the line. A triangle inside one layer (a flat 2D plane) is lightest, one tilted across two layers is deeper, and one spanning three layers is deepest; overlaps add up. The "Fill the planes between steps" checkbox under the line toggle turns it on and off |
| `cross` | `#max=8192&lines=1&planes=1&cross=1` | With `planes=1`, hides the planes, the line and the primes, and draws only the points where one plane cuts through another, each colored by the layer it sits nearest. Triangles lying flat in the same layer overlap rather than cross, so they add no points. The number of crossings grows with the square of the number of primes, so counting stops at 160,000 points and the note under the checkbox says how far it got. The "Only show the points where the planes intersect" checkbox under the plane toggle turns it on and off, and it and `solid` switch each other off |
| `solid` | `#max=8192&lines=1&planes=1&solid=1` | With `planes=1`, replaces the drawing with one solid: the convex hull of all the primes in range, the tightest closed shape that holds them, drawn opaque and lit, each face in the color of its layer. The "Close it all into one solid" checkbox under the plane toggle turns it on and off |
| `pi` | `#max=8192&pi=1` | Shows the chart of π(x), the exact count of primes, against Li(x) = ∫₂ˣ dt / ln t. Its x axis follows the tree's growth. The "Plot π(x) against Li(x)" checkbox turns it on and off |
| `zeros` | `#max=100&zeros=10` | Adds Riemann's explicit formula to the chart, using the first 1 to 200 zeros of ζ(s). Each zero adds one wave, and together they rebuild the staircase. Implies `pi=1`. The "Add Riemann's waves" checkbox and the slider under it set it |
| `gap` | `#max=50000&zeros=200&gap=1` | Plots π(x) − Li(x) instead, with the bound √x · ln x / 8π that holds from x = 2657 if the Riemann Hypothesis is true. Implies `pi=1`. The "Show the gap" checkbox turns it on and off |
| `psi` | `#max=8192&psi=1&zeros=50` | Swaps π(x) for Chebyshev's ψ(x) = Σ ln p over prime powers ≤ x, whose trend is x itself and whose explicit formula is one √x · cos(γ ln x) wave per zero. Works with `zeros` and `gap` (the RH bound becomes √x · ln²x / 8π). Implies `pi=1`. The "Weigh each prime by ln p" checkbox turns it on and off |
| `zeta` | `#zeta=120` | Shows the zeta plane: a map of ζ(s) across the critical strip up to that height (30 to 390), color for phase and brightness for size, with the zeros ringed on Re s = ½. The "Show the zeta plane" checkbox and its height slider set it. The "Check the zeros" button counts the zeros below that height by the argument principle and compares with the sign changes on the line |
| `curve` | `#max=8192&curve=4` | Shows the Fermat curve xᵐ + yᵐ = 1 over 𝔽ₚ for m = 3, 4, 8 or 16 and the primes p ≡ 1 mod m up to the growth front (at most 20,000): the zeros of each curve's zeta function on their circle of radius √p, and the point counts inside the bound 2g√p. The "Show Fermat curves over finite fields" checkbox and its menu set it |
| `stack` | `#max=8192&stack=16` | Shows the L-function stack: ζ(s) and every Dirichlet character whose conductor divides that power of two (4 to 128), one sheet each, with their zeros. `sh=40` sets the height (10 to 80). The "Check every zero" button counts the zeros of each L-function by the argument principle and compares with the sign changes on the line |
| `prog` | `#max=100000&stack=128&prog=1&zeros=1&gap=1` | With `stack`, charts ψ(x; q, 1), the primes one more than a multiple of q, against x/φ(q), lights those primes in the tree, and draws the waves from every zero in the stack below its height. For q = 2ⁿ⁺² these are the only primes that can divide Fₙ. Implies `pi=1` |
| `fdiv` | `#max=5000000&fdiv=1` | Highlights the primes that divide a Fermat number and lists which one each divides. The "Only primes that divide a Fermat number" checkbox turns it on and off |
| `quartic` | `#max=8192&quartic=1&p=73` | Highlights the primes p = x² + 64y², which by Gauss are the primes ≡ 1 mod 8 where 2 is a 4th power. While it, `fdiv` or `narrow` is on, a selected prime also shows its form (x² + 64y², or x² + 16y² with y odd) and the order of 2 mod p. The "Only primes where 2 is a 4th power" checkbox turns it on and off |
| `crypto` | `#max=100000&crypto=1` | Highlights the primes used in cryptography: named ones such as 3329 (ML-KEM), 12289 (Falcon) and 65537 (the RSA exponent), then every safe prime p = 2q + 1, the kind Diffie-Hellman uses. It also opens a popup, which you can drag by its title bar, explaining why the largest prime factor of p − 1 matters for security, with a Show button for each named prime. The "Only primes used in cryptography" checkbox turns it on and off. `crypto=others` lights every other prime instead, as the "Show the non-crypto primes" button under the checkbox does |
| `narrow` | `#max=5000000&narrow=5&step=2` | Narrows the primes that could divide Fₙ (n = 2 to 12) in three steps, chosen with `step`: 1, p ≡ 1 mod 2ⁿ⁺²; 2, the order of 2 mod p has power-of-2 part 2ⁿ⁺¹; 3, the order is exactly 2ⁿ⁺¹, which leaves the factors. For F₅ up to 5,000,000 the counts are 5,460, 1,840 and 1. The "Narrow down the primes that could divide a Fermat number" checkbox, its menu and its three buttons set it. The tree shows one highlight at a time, so `root`, `fdiv`, `quartic`, `crypto` and `narrow` switch each other off |
| `fill` | `#max=2000000&fill=0` | `fill=0` removes the shading between each prime's children, which is on by default so the feathers read as solid shapes. The "Fill in the feathers" checkbox turns it on and off |

## Controls

Play or pause the growth, scrub with the slider, tap a dot to trace its line back to 2, search for a
prime (up to 10,000,000), set the upper limit, fill in the feathers, join all the primes in order, size the generation rings by largest prime, plot π(x) against Li(x) and add Riemann's waves from up to 200 zeta zeros, pick which generations to show from the color key, go full screen, drag to rotate the tree on both axes, pinch or scroll to zoom, and shift-drag to pan when zoomed in. Each
generation is its own layer. A double-click or the reset button restores the starting view. Visitors who prefer reduced motion see the finished tree without the animation.

"Move to sound" turns the tree into a music visualization. It listens to the microphone or any other audio input, to the sound of a browser tab or the screen, or to an audio file played on the page. Each prime listens to the band of pitches that matches its size, both taken on a log scale, so the small primes near the center follow the bass and the rims follow the treble. A prime's dot swells with the loudness of its band, the line brightens with the overall level, the bass pushes the layers apart, and the middle of the range turns the tree. Only loudness per band is measured; nothing is recorded, saved or sent. Listening needs https or localhost.

To use music already playing on the computer:

- **Any browser, Mac or PC:** play the file on the page with "An audio file".
- **Chrome or Edge:** pick "Sound from a browser tab or the screen" and share the tab that's playing, with "Share tab audio" on. On Windows, sharing the entire screen with "Share system audio" picks up every app. Safari and Firefox can't share sound this way.
- **Any app, Mac:** install a free loopback driver such as BlackHole, send the output to it (with a Multi-Output Device in Audio MIDI Setup so you still hear it), and choose BlackHole as the input.
- **Any app, Windows:** turn on "Stereo Mix" in the Sound control panel, or install VB-Audio Virtual Cable, and choose it as the input.

## Notes

- Fonts come from Google Fonts (Playfair Display and Outfit) and load only after consent. If they are blocked, the
  page falls back to system fonts. To self-host them, change the `FONTS` address in `app.js` and drop the dialog.
- Everything is computed in the browser. Building the tree takes milliseconds, even at its 10,000,000 limit.
- The zeta plane evaluates ζ(s) off the line by Euler–Maclaurin summation with at least |Im s| terms and eight
  Bernoulli corrections, good to about 10 places in the strip at the heights shown. The zero check computes N(T) by the
  argument principle, following arg ζ(s) from 2 to 2 + iT to ½ + iT with steps refined until it turns by less than one
  radian, and compares with the sign changes of Z(t) on the line. That is the method behind the numerical verification of
  the Riemann Hypothesis, run here on a small scale.
- The Fermat curve's zeros are the Jacobi sums −J(χᵃ, χᵇ) for a character χ of order m, computed from a table of
  discrete logarithms. Each prime's point count, p + 1 minus the sum of its zeros, is checked against a direct count
  of the solutions that uses no characters.
- L(s, χ) is summed directly for the first qM terms and finished residue by residue with Euler–Maclaurin. On the
  critical line the root number, from the Gauss sum, turns it into a real function Z(t, χ) whose sign changes are the
  zeros. The scan starts on the real axis, because one character mod 128 has a zero at height 0.018; the
  argument-principle check is what caught that zero when an earlier scan began just above it. As a precaution the scan
  also looks inside any dip that turns back without crossing, for a pair of zeros within one step. The 4,633 zeros of
  the 63 L-functions mod 128 below height 80 take a second or two.
- The chart's zeta zeros come from the Riemann–Siegel formula, found as sign changes of Z(t). The first ten are
  hard-coded to 9 places, and the rest are good to about 0.001, which is far finer than the chart can show. The
  explicit formula is π(x) = R(x) − Σ R(x^ρ) − 1/ln x + arctan(π/ln x)/π, with each Li(x^ρ) from its
  asymptotic series. With 200 zeros it is within about 0.1 of the true count up to 50,000.
- The tree is drawn up to 10,000,000. Past that, web workers run a segmented sieve upward, keeping an exact
  count and the largest prime rather than a list, so memory stays flat. It uses every CPU core but one,
  and needs the page served over http rather than opened as a file.
- Counting covers about 10¹⁰ numbers a second on an 18-core M5 Pro, but the top limit would still take
  millions of years, so very large limits run until a visitor stops them. The sieve stops at 2⁵³ in any case.

## Prime reference

`primes-reference.json` holds 112 checkpoints. Each one gives a position `x`, the exact count of primes up to
it (`pi`), the largest prime at or below it (`largest`) and its `source`. A count starts from the nearest
checkpoint below the limit, so a limit on a checkpoint needs no sieving, and any limit up to 10¹² is within
about a second of one. If the file can't be read, counting starts at 2 and gets the same answer more slowly.

| Range | Spacing | Counts come from |
| --- | --- | --- |
| 10¹⁰ to 10¹² | Every 10¹⁰ | This repo's sieve, which must match OEIS A006880 at each power of ten |
| 10¹³ to 10²⁴ | Each power of ten | [OEIS A006880](https://oeis.org/A006880), not checked here |

Counts for limits past 10¹² inherit that published starting value. Past 2⁵³ the page can only show the
published count, because the sieve can't start there. Every `largest` value is proven prime by Miller-Rabin
with the first 13 prime bases, which is exact below 3.3 × 10²⁴.

To rebuild it, which takes a few minutes on all cores but one:

```bash
curl -o b006880.txt https://oeis.org/A006880/b006880.txt
node tools/build-prime-reference.mjs b006880.txt primes-reference.json
```
- Tested in Chrome at desktop and phone sizes, in both themes.

## Next steps

The one hard step is factoring p − 1 to find a prime's parent. That fits
[qubolts](https://github.com/abnermusonda/qubolts), so the plan is an honest quantum demo rather than a
speedup:

1. **Big-number lookup.** Extend "Find a prime" with BigInt, primality testing and Pollard rho in a web
   worker, so it can show the line of descent, factorisations and closest primes for numbers far past
   65,536. Listing every prime at that scale isn't possible, so these numbers get a path, not a tree.
2. **A `factoring` qubolt.** Encode p × q = N as a QUBO. Use a compact encoding, because the plain
   multiplication circuit needs 176 variables at 16 bits and `leap_qpu` caps at 150. Factoring is outside
   the qubolts adtech and martech scope, so it may belong in `examples/`.
3. **A small API.** The page is static and a D-Wave token can't go in browser code, so add an Azure
   Function that wraps `qubolts.solve()`. Rate-limit it, because each QPU call costs money.
4. **A "Factor on QPU" button.** Show the classical answer instantly, then the quantum attempt beside it
   with its time and variable count. The browser checks the result by multiplying. Every p − 1 in the tree
   is at most 16 bits, which is within reach of today's annealers.

**For the resolver:** use a trivial `baseline()` and report the Pollard rho comparison separately, or
`solve()` can never show the QPU adding anything. Cast sample values to `int` before decoding, because
numpy `int8` values overflow when shifted.

**What to expect:** a prototype on the local `sa` backend (5 numbers per size, 500 reads, 2,000 sweeps)
factored 5/5 at 12 bits, 4/5 at 16, 1/5 at 20 and none from 24 to 36, against microseconds for Pollard
rho. That's simulated annealing, not a QPU run, so real hardware results are still unknown. The
[record for a quantum annealer](https://www.nature.com/articles/s41598-024-53708-7.pdf) is 23 bits.
Shor's algorithm is the real speedup, but it needs gate-model hardware and isn't a QUBO problem.
