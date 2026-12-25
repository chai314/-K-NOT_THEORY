# Literature

"Read" = the relevant passage was read in the source. "Second-hand" = known through a paper that quotes it, or through this repository's `wiki/` (branch `main`).

## Used in the proofs
| Source | Used for | Status |
|---|---|---|
| I. Dynnikov, M. Prasolov, *Bypasses for rectangular diagrams. Proof of Jones' conjecture and related questions*, arXiv 1206.0898 | TB(K) + TB(mK) = -alpha(K): equation (2) with Corollary 3 | read |
| P. Cromwell, *Embedding knots and links in an open book I*, Topology Appl. 64 (1995) 37-58 | alpha(K # K') = alpha(K) + alpha(K') - 2; alpha >= 2 b(K) | second-hand |

## Arc index
| Source | Content | Status |
|---|---|---|
| Y. Bae, C.-Y. Park, *An upper bound of arc index of links*, Math. Proc. Camb. Phil. Soc. 129 (2000) 491-500 | alpha <= c + 2 for nonsplit links | second-hand |
| H. Morton, E. Beltrami, *Arc index and the Kauffman polynomial*, Math. Proc. Camb. Phil. Soc. 123 (1998), DOI 10.1017/S0305004197002090 | Corollary 6: alpha >= c + 2 for alternating links | read |
| G. T. Jin, W. K. Park, *Prime knots with arc index up to 11...*, arXiv 1010.3005 | alpha <= c for non-alternating prime knots; tables | second-hand |

So for alternating knots the conjecture reads **Len(K) >= 4 c(K) + 12**. That special case may be easier and is interesting alone.

## Lattice length
| Source | Content | Status |
|---|---|---|
| Y. Diao, *Minimal knotted polygons on the cubic lattice*, J. Knot Theory Ramif. 2 (1993) | Len(3_1) = 24, least for all nontrivial knots | second-hand |
| R. Scharein et al., *Bounds for the minimum step number of knots in the simple cubic lattice*, 2009 | 4_1: 30, 5_1: 34, table to 10 crossings | second-hand |
| E. J. Janse van Rensburg, S. D. Promislow, *Minimal knots in the cubic lattice*, 1995 | Len(K # K') <= Len(K) + Len(K'); limit Len(nK)/n | second-hand |
| E. J. Janse van Rensburg, A. Rechnitzer, 2011 | families that grow by 10; sums of trefoils 24 + 16(n - 1) for n <= 6 | second-hand |
| Y. Diao, *Braid index bounds ropelength from below*, arXiv 1901.10663 | Len > braid index | read |
| Y. Diao, *The ropelength conjecture of alternating knots*, arXiv 2208.00123 | 4 Len + 6 >= c for alternating knots | second-hand |
| K. Hong, S. No, S. Oh, arXiv 1411.1849 | knot with alpha pages -> lattice knot with alpha - 1, alpha - 1, alpha sticks; quadratic upper bounds for Len | second-hand |
| C. Adams et al., *Stick index of knots and links in the cubic lattice*, arXiv 1205.5256 | lattice stick number <= 6 alpha - 16 | second-hand |

## Compared with what is published
Known linear lower bounds are Len > b(K), and Len >= (c - 6)/4 for alternating knots. Our theorem gives Len >= (29/9)(c + 2) for alternating knots and Len >= (58/9) b.
**Novelty is not certain.** A search by a small agent (abstracts and snippets only), and the 66 papers in the wiki, show no lower bound for Len, stick number or ropelength by arc index. An expert should confirm it before anybody claims it is new.

## Not read, worth reading
1. Adams et al. 1205.5256 in full: does any argument there bound the stick number from **below** by alpha?
2. Huh-Oh 2005 on lattice stick numbers (behind a paywall, in `READING_LIST.md` on `main`).
3. L. Ng, arXiv math/0612356, on arc index and Thurston-Bennequin numbers.
4. Dynnikov, *Arc-presentations of links: monotonic simplification*: exchange moves could be the way to treat bundles of parallel strands as one object (Road 6).
