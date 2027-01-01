# Raw results behind the third paper

Written and run by Claude (Anthropic) for the paper "Certified reference decisions for testing surface-code decoders on hardware data" (`paper3/`).
The certified data set itself is in `reference/dataset/`. `python paper3/tables.py` turns both into the tables, figures and numbers of the paper.

| Folder | Content | In the paper |
|---|---|---|
| `decoders_on_certified_shots` | decisions of Tesseract, Frontier and Guided Frontier on the 10,000 shots, plan, check of the certificates | Section 4 |
| `tight` | tighter enclosures for the 8,000 distance-5 shots, plan written before the run, program | Section 5.1 |
| `calibration`, `cause` | chip against fitted model, 400,000 shots and more; exploratory; `calibration/odd_shots.py`: the same decoder on the 200,000 odd-numbered shots | Section 5.2 |
| `long_shots` | 100 shots with 30 cycles at distance 7 | Section 3 |
| `speed_accuracy` | the fast decoder against others (typed into Table 5) | Section 6 |
| `ceiling` | programs and result for a box of rates (typed into Table 6) | Appendix A |
| `odd` | proven limits for all 200,000 odd-numbered distance-5 shots, plan written before the run; `merge.py`, `test.py`, `result.txt`; `blocks.py`: a test without independence of neighbouring shots, added later | Section 5.1 |
| `risk` | risk limits proven by the Lean program (`recheck --risk`), one line per shot, plan | Sections 2 and 5.1 |
| `fresh` | the test of Section 5.1 repeated on 16,000 other shots, plan written before the run; coverage at distance 7 | Section 5.1 |
| `dependence` | are the outcomes of neighbouring shots independent? | Section 5.1 |
| `recheck` | output of the proven Lean program (`lean/recheck`), one line per shot | Section 2 |
| `exact` | class weights by exact contraction for 507 shots, plan and program | Section 2 |
| `exactness` | comparison with exact class weights | Section 2 |

Programs are kept as they were run, some with paths of the machine they ran on. Large intermediate files are left out.
Frontier and Guided Frontier are not included. Google's data: doi:10.5281/zenodo.13273331, CC BY 4.0.
