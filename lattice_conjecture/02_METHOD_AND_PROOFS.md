# The method, and the two proofs

This is a guide. The full proofs with figures are in `../arc_index/arc_index_bound.tex`. If they differ, the paper is right.

## 1. The idea
Let TB(K) be the greatest Thurston-Bennequin number of K, and mK its mirror image.

**Theorem (Dynnikov-Prasolov, arXiv 1206.0898).** TB(K) + TB(mK) = - alpha(K). It is their equation (2) together with Corollary 3.

Take two contact structures on R^3 whose planes contain the vertical direction and turn about it at the same speed, in opposite senses. Heights are scaled so that the planes make a half-turn per unit of height. A horizontal line is Legendrian exactly at heights of one class mod 1, which depends on its direction. A vertical line is always Legendrian.

**Keep the projection of the polygon and change only heights.** If the order (over/under) at crossings is kept, the knot type is kept. Do this once for each structure so that the curve is Legendrian. Then alpha(K) is at most the difference of the two contact framings.

## 2. The master inequality
A *joint* is the passage from one horizontal piece to the next, with a turn t (in half-turns, |t| <= 1) and a change of height. Let D+ and D- be the changes of height in the two structures. If both sets of heights keep the order at all crossings, then

    alpha(K) <= 1/2 * sum over joints of ( |D+ - t| + |D- + t| ).

So the problem is purely about heights: **keep the order, and keep the total variation small.**

## 3. The optimum W
For one axis let W be the least value of the right side over all allowed heights, with the horizontal pieces being the maximal straight sticks. W is found by linear programs, or minimum cuts (`W.py`, `W.hpp`), and a choice of signs at reversals.
Dual view: a flow that goes up at crossings and down along vertical edges, with capacity 1/2 on each vertical edge. This explains where W is large: stacks of strands that cross each other at neighbouring levels.

## 4. First proof: 6 alpha <= L + C
1. At level k give every stick height about k/2. So heights are squeezed by one half.
2. x-sticks need integer heights and y-sticks half-integer heights. A stick whose class does not fit is moved by 1/2, up in one structure and down in the other. Four choices (parity, sign).
3. The order at crossings is kept in all four choices: perpendicular sticks at levels k < k' always differ by at least 1/2 in the right sense.
4. The mean cost over the four choices is l/2 for a vertical stick of length l and 1/2 for a corner.
5. So alpha <= E_z/2 + C_z/2 for the z-axis. Add the three axes: 3 alpha <= (L + C)/2.

Since C <= L, Len >= 3 alpha. If K is the unknot this fails (square: 12 > 8), because a planar polygon has an axis without joints of the needed kind.

**Where it loses:** a corner costs as much as a vertical edge. It is sharp in slope only if C is near L.

## 5. A lemma on shortest polygons
**A shortest polygon of a nontrivial knot has no three consecutive edges a, b, -a.** They are three sides of a unit square. The fourth side is free, because its two ends already have both their edges in the path. Replace three edges by one.
This is the only property of shortest polygons that any of our proofs uses.

## 6. Second proof: 29 alpha <= 9 L (halving)
1. Join every second vertex: v0 v2 v4 ... and v1 v3 v5 ... Both polygons have type K. Their sides ("steps") are diagonals of unit squares, or straight of length 2.
2. All vertices of one halved polygon have the same parity of x + y + z. So two vertices over the same point differ in level by at least 2. This is the room that the first proof does not have.
3. Give a step with midpoint level m the unique height of its class in the window [c + m/2, c + m/2 + 1), and average over c in [0, 1).
4. Mean cost of a joint: max(|change of m/2|, |t|).
5. **Two diagonal steps are never in wrong order** (four cases).
6. Straight steps can cause wrong orders. Repair: lift the upper strand by 1 on a very short piece, cross, go down. Cost exactly 1.
7. Before all this the vertices are shifted a little to make crossings generic. The side of the shift is free. A column of vertices touches at most two parallel straight steps, one below and one above, so all choices can be made at the same time. With good choices the mean number of wrong orders is at most N/2 + h/4 for each halved polygon and axis. N = number of non-vertical straight steps; h = number of *hooks*, that is edges c, a, a, -c.
8. Add six cases (two halved polygons, three axes). A finite computation over words of 6 edges gives 12 T* + 5 C + 3 h* <= 25 L, T* = total cost of joints. It uses 2262 states and 9534 arcs, and an integer potential with largest value 13 (`check_words.py`).
9. Result: 72 alpha <= 37 L - 17 C. Good for many corners. Add 17 times the first theorem: 174 alpha <= 54 L.

**Where it loses:** equality needs corner density 25/29 and the worst words at the same time.

## 7. How the proofs were tested (this does not replace a review)
| Test | Result |
|---|---|
| heights of the first proof on 1295 polygons (`thm.cpp`), exact | no wrong order, mean equals E/2 + C/2 always, never below alpha |
| the same on the 249 table polygons (`check_heights.py`), exact | pass |
| halving with the shift rule of the paper on 249 polygons and 150 dense random ones (`check_order.py`), floating point | no wrong order between diagonal steps, mean charge never above the bound |
| the word computation (`check_words.py`), integers | holds |

## 8. Points a referee should attack first
1. Lemma "straight steps" in Section 8 of the paper: the case analysis, and that the shifts can be chosen at the same time.
2. Lemma "order": the four cases, above all steps that share an end point in projection.
3. The reduction from the shifted polygon to the limit eps -> 0.
4. The sign conventions in the quoted theorem.
5. That the halved polygon really has type K when the skipped corners touch each other.
