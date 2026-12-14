import Challenge
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

namespace Annular

noncomputable section

structure Nodes where
  lo : ℝ
  mid : ℝ
  hi : ℝ
  lower : -1 ≤ lo
  left : lo < mid
  right : mid < hi
  upper : hi ≤ 1

def Nodes.flip (pts : Nodes) : Nodes :=
  ⟨-pts.hi, -pts.mid, -pts.lo, neg_le_neg pts.upper, neg_lt_neg pts.right,
    neg_lt_neg pts.left, by simpa using neg_le_neg pts.lower⟩

def Fits (pts : Nodes) (wtL wtR : ℝ) (fn : ℝ → ℝ) : Prop :=
  fn pts.mid = wtL * fn pts.lo + wtR * fn pts.hi

def Below (pts : Nodes) (wtL wtR : ℝ) (fn : ℝ → ℝ) : Prop :=
  fn pts.mid ≤ wtL * fn pts.lo + wtR * fn pts.hi

def Chord (pts : Nodes) (fn : ℝ → ℝ) : Prop :=
  (pts.hi - pts.lo) * fn pts.mid ≤
    (pts.hi - pts.mid) * fn pts.lo + (pts.mid - pts.lo) * fn pts.hi

structure Falling (pts : Nodes) (fn : ℝ → ℝ) : Prop where
  pos : 0 < fn pts.hi
  right : fn pts.hi ≤ fn pts.mid
  left : fn pts.mid ≤ fn pts.lo
  chord : Chord pts fn

variable {pts : Nodes} {fn gn : ℝ → ℝ} {wtL wtR : ℝ}

theorem Falling.mul (hf : Falling pts fn) (hg : Falling pts gn) :
    Falling pts (fun val => fn val * gn val) := by
  have fm := hf.pos.trans_le hf.right
  have gm := hg.pos.trans_le hg.right
  refine ⟨mul_pos hf.pos hg.pos, mul_le_mul hf.right hg.right hg.pos.le fm.le,
    mul_le_mul hf.left hg.left gm.le (fm.le.trans hf.left), ?_⟩
  unfold Chord
  have first := mul_le_mul_of_nonneg_right hf.chord gm.le
  have second := mul_le_mul_of_nonneg_left hg.chord fm.le
  have crossL := mul_nonneg (sub_nonneg.mpr pts.right.le)
    (mul_nonneg (sub_nonneg.mpr hf.left) (sub_nonneg.mpr hg.left))
  have crossR := mul_nonneg (sub_nonneg.mpr pts.left.le)
    (mul_nonneg (sub_nonneg.mpr hf.right) (sub_nonneg.mpr hg.right))
  linarith only [first, second, crossL, crossR]

theorem remove_factor {coeff : ℝ} (hc : 0 < coeff) (hl : 0 < 1 + coeff * pts.lo)
    (fm : 0 ≤ fn pts.mid)
    (hf : Fits pts wtL wtR (fun val => fn val * (1 + coeff * val)))
    (hg : Fits pts wtL wtR (fun val => fn val * gn val)) (conv : Falling pts gn) :
    wtL * fn pts.lo + wtR * fn pts.hi ≤ fn pts.mid := by
  unfold Fits at hf hg
  have span := pts.left.trans pts.right
  have htop : 0 < 1 + coeff * pts.hi := by nlinarith
  have det : 0 < (1 + coeff * pts.hi) * gn pts.lo - (1 + coeff * pts.lo) * gn pts.hi := by
    apply sub_pos.mpr
    exact (mul_lt_mul_of_pos_right (show 1 + coeff * pts.lo < 1 + coeff * pts.hi by
      nlinarith) conv.pos).trans_le (mul_le_mul_of_nonneg_left
        (conv.right.trans conv.left) htop.le)
  apply le_of_mul_le_mul_left _ det
  have chord := conv.chord
  unfold Chord at chord
  linarith only [mul_nonneg (mul_nonneg hc.le fm) (sub_nonneg.mpr chord),
    congrArg (fun val => val * (gn pts.lo - gn pts.hi)) hf,
    congrArg (fun val => val * (coeff * (pts.hi - pts.lo))) hg]

def line (coeff val : ℝ) := 1 + coeff * val

def Valid (coeff : ℝ) := 0 < coeff ∧ coeff < 1

theorem line_pos {coeff val : ℝ} (hc : Valid coeff) (hv : -1 ≤ val) :
    0 < line coeff val := by
  unfold line
  nlinarith [hc.1, hc.2]

theorem line_lt {coeff low high : ℝ} (hc : Valid coeff) (hlt : low < high) :
    line coeff low < line coeff high := by
  unfold line
  linarith only [mul_lt_mul_of_pos_left hlt hc.1]

theorem falling_line (pts : Nodes) {coeff : ℝ} (hc : Valid coeff) :
    Falling pts (fun val => line coeff (-val)) := by
  refine ⟨line_pos hc (neg_le_neg pts.upper), (line_lt hc (neg_lt_neg pts.right)).le,
    (line_lt hc (neg_lt_neg pts.left)).le, ?_⟩
  unfold Chord line
  exact le_of_eq (by ring)

theorem falling_inv (pts : Nodes) {coeff : ℝ} (hc : Valid coeff) :
    Falling pts (fun val => (line coeff val)⁻¹) := by
  have low := line_pos hc pts.lower
  have mid := low.trans (line_lt hc pts.left)
  have high := mid.trans (line_lt hc pts.right)
  refine ⟨inv_pos.mpr high, ?_, ?_, ?_⟩
  · simpa only [one_div] using one_div_le_one_div_of_le mid (line_lt hc pts.right).le
  · simpa only [one_div] using one_div_le_one_div_of_le low (line_lt hc pts.left).le
  · unfold Chord
    field_simp
    unfold line
    have gap := mul_nonneg (sq_nonneg coeff) (mul_nonneg (sub_nonneg.mpr pts.left.le)
      (mul_nonneg (sub_nonneg.mpr pts.right.le) (sub_nonneg.mpr (pts.left.trans pts.right).le)))
    linarith only [gap]

def poly (params : List ℝ) (val : ℝ) : ℝ := (params.map (fun coeff => line coeff val)).prod

theorem poly_cons (coeff : ℝ) (params : List ℝ) (val : ℝ) :
    poly (coeff :: params) val = poly params val * line coeff val := by
  simp [poly, mul_comm]

theorem poly_pos {params : List ℝ} (valid : ∀ coeff ∈ params, Valid coeff)
    {val : ℝ} (hv : -1 ≤ val) : 0 < poly params val := by
  induction params with
  | nil => simp [poly]
  | cons head tail ih =>
    rw [poly_cons]
    exact mul_pos (ih (fun coeff mem => valid coeff (List.mem_cons_of_mem _ mem)))
      (line_pos (valid head (by simp)) hv)

theorem falling_ratio (pts : Nodes) {params : List ℝ} (valid : ∀ coeff ∈ params, Valid coeff) :
    Falling pts (fun val => poly params (-val) / poly params val) := by
  induction params with
  | nil =>
    simp only [poly, List.map_nil, List.prod_nil, div_one]
    exact ⟨one_pos, le_rfl, le_rfl, by unfold Chord; exact le_of_eq (by ring)⟩
  | cons head tail ih =>
    have hc := valid head (by simp)
    have prev := ih (fun coeff mem => valid coeff (List.mem_cons_of_mem _ mem))
    simpa only [poly_cons, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using prev.mul ((falling_line pts hc).mul (falling_inv pts hc))

theorem change_one {params : List ℝ} {old new : ℝ} (valid : ∀ coeff ∈ params, Valid coeff)
    (hc : Valid old) (hle : old ≤ new)
    (hf : Fits pts wtL wtR (poly (old :: params)))
    (hg : Fits pts wtL wtR (fun val => poly (old :: params) (-val))) :
    Below pts wtL wtR (poly (new :: params)) := by
  have low := poly_pos valid pts.lower
  have mid := poly_pos valid (pts.lower.trans pts.left.le)
  have high := poly_pos valid (pts.lower.trans (pts.left.trans pts.right).le)
  have ratio := (falling_ratio pts valid).mul (falling_line pts hc)
  have aux : Fits pts wtL wtR (fun val => poly params val *
      (poly params (-val) / poly params val * line old (-val))) := by
    unfold Fits at hg ⊢
    simp only [poly_cons] at hg
    have cancel (val : ℝ) (pos : 0 < poly params val) :
        poly params val * (poly params (-val) / poly params val * line old (-val)) =
          poly params (-val) * line old (-val) := by field_simp
    simp only [cancel _ mid, cancel _ low, cancel _ high]
    exact hg
  simp only [Fits, poly_cons, line] at hf
  have rem := remove_factor (fn := poly params) hc.1 (line_pos hc pts.lower) mid.le hf aux ratio
  simp only [Below, poly_cons, line]
  apply le_of_mul_le_mul_left _ hc.1
  linarith only [congrArg (fun val => new * val) hf,
    mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr rem)]

def reflFn (fn : ℝ → ℝ) (val : ℝ) := fn (-val)

structure OrderedEnds (pts : Nodes) (fn : ℝ → ℝ) : Prop where
  pos : 0 < fn pts.lo
  inc : fn pts.lo < fn pts.hi
  revPos : 0 < fn (-pts.hi)
  dec : fn (-pts.hi) < fn (-pts.lo)

def det (fn : ℝ → ℝ) (low high : ℝ) := fn high * fn (-low) - fn low * fn (-high)

def score (pts : Nodes) (fn : ℝ → ℝ) :=
  (det fn pts.mid pts.hi + det fn pts.lo pts.mid) / det fn pts.lo pts.hi

theorem OrderedEnds.det_pos (ok : OrderedEnds pts fn) : 0 < det fn pts.lo pts.hi := by
  unfold det
  exact sub_pos.mpr ((mul_lt_mul_of_pos_right ok.inc ok.revPos).trans
    (mul_lt_mul_of_pos_left ok.dec (ok.pos.trans ok.inc)))

theorem weights (ok : OrderedEnds pts fn) :
    ∃ wtL wtR, Fits pts wtL wtR fn ∧ Fits pts wtL wtR (reflFn fn) ∧
      score pts fn = wtL + wtR := by
  refine ⟨det fn pts.mid pts.hi / det fn pts.lo pts.hi,
    det fn pts.lo pts.mid / det fn pts.lo pts.hi, ?_, ?_, add_div ..⟩
  all_goals
    have hd := ok.det_pos.ne'
    simp only [Fits, reflFn]
    field_simp
    unfold det
    ring

theorem bound_score (ok : OrderedEnds pts fn) (hf : Below pts wtL wtR fn)
    (hg : Below pts wtL wtR (reflFn fn)) : score pts fn ≤ wtL + wtR := by
  apply (div_le_iff₀ ok.det_pos).mpr
  unfold Below at hf hg
  unfold reflFn at hg
  unfold det
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ok.dec.le),
    mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ok.inc.le)]

theorem poly_mono {params : List ℝ} (valid : ∀ coeff ∈ params, Valid coeff)
    {low high : ℝ} (hl : -1 ≤ low) (hlt : low < high) : poly params low ≤ poly params high := by
  induction params with
  | nil => simp [poly]
  | cons head tail ih =>
    have rest := fun coeff mem => valid coeff (List.mem_cons_of_mem head (l := tail) mem)
    have hc := valid head (by simp)
    rw [poly_cons, poly_cons]
    exact mul_le_mul (ih rest) (line_lt hc hlt).le (line_pos hc hl).le
      (poly_pos rest (hl.trans hlt.le)).le

theorem poly_strict {params : List ℝ} {head : ℝ} (hc : Valid head)
    (valid : ∀ coeff ∈ params, Valid coeff) {low high : ℝ} (hl : -1 ≤ low) (hlt : low < high) :
    poly (head :: params) low < poly (head :: params) high := by
  rw [poly_cons, poly_cons]
  exact (mul_lt_mul_of_pos_left (line_lt hc hlt) (poly_pos valid hl)).trans_le
    (mul_le_mul_of_nonneg_right (poly_mono valid hl hlt) (line_pos hc (hl.trans hlt.le)).le)

theorem poly_ends (pts : Nodes) {params : List ℝ} {head : ℝ} (hc : Valid head)
    (valid : ∀ coeff ∈ params, Valid coeff) : OrderedEnds pts (poly (head :: params)) := by
  have allValid : ∀ coeff ∈ head :: params, Valid coeff := by simpa using And.intro hc valid
  have span := pts.left.trans pts.right
  exact ⟨poly_pos allValid pts.lower, poly_strict hc valid pts.lower span,
    poly_pos allValid (neg_le_neg pts.upper), poly_strict hc valid (neg_le_neg pts.upper)
      (neg_lt_neg span)⟩

theorem score_change (pts : Nodes) {params : List ℝ} {old new : ℝ}
    (valid : ∀ coeff ∈ params, Valid coeff) (hc : Valid old) (hd : Valid new) (hle : old ≤ new) :
    score pts (poly (new :: params)) ≤ score pts (poly (old :: params)) := by
  obtain ⟨wtL, wtR, hf, hg, eq⟩ := weights (poly_ends pts hc valid)
  rw [eq]
  refine bound_score (poly_ends pts hd valid) (change_one valid hc hle hf hg) ?_
  have rev : Fits pts.flip wtR wtL (poly (old :: params)) := by
    simpa only [Fits, Nodes.flip, reflFn, add_comm] using hg
  have rev' : Fits pts.flip wtR wtL (fun val => poly (old :: params) (-val)) := by
    simpa only [Fits, Nodes.flip, neg_neg, add_comm] using hf
  simpa only [Below, Nodes.flip, reflFn, add_comm] using change_one valid hc hle rev rev'

theorem score_list (pts : Nodes) (first second : ℕ → ℝ)
    (ha : ∀ idx, Valid (first idx)) (hb : ∀ idx, Valid (second idx))
    (hle : ∀ idx, first idx ≤ second idx) (indices : List ℕ) (extra : List ℝ)
    (valid : ∀ coeff ∈ extra, Valid coeff) :
    score pts (poly (indices.map second ++ extra)) ≤
      score pts (poly (indices.map first ++ extra)) := by
  induction indices generalizing extra with
  | nil => exact le_rfl
  | cons head tail ih =>
    have rest : ∀ coeff ∈ tail.map second ++ extra, Valid coeff := by
      intro coeff mem
      rcases List.mem_append.mp mem with lhs | rhs
      · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp lhs
        exact hb idx
      · exact valid coeff rhs
    have step := ih (first head :: extra) (by simpa using And.intro (ha head) valid)
    have swap (params : List ℝ) : poly (params ++ first head :: extra) =
        poly (first head :: (params ++ extra)) := by
      funext val
      simp [poly, mul_left_comm]
    rw [swap, swap] at step
    exact (score_change pts rest (ha head) (hb head) (hle head)).trans step

def infPoly (params : ℕ → ℝ) (val : ℝ) := ∏' idx, line (params idx) val

open Filter Topology

theorem poly_limit {params : ℕ → ℝ} (hs : Summable params) (val : ℝ) :
    Tendsto (fun count => poly ((List.range count).map params) val) atTop (𝓝 (infPoly params val)) := by
  have eq (count : ℕ) : poly ((List.range count).map params) val =
      ∏ idx ∈ Finset.range count, line (params idx) val := by
    induction count with
    | zero => simp [poly]
    | succ count ih =>
      rw [Finset.prod_range_succ, ← ih, List.range_succ]
      simp [poly]
  simp_rw [eq]
  exact (Real.multipliable_one_add_of_summable (hs.mul_right val)).tendsto_prod_tprod_nat

theorem score_limit (pts : Nodes) {params : ℕ → ℝ} (hs : Summable params)
    (hne : det (infPoly params) pts.lo pts.hi ≠ 0) :
    Tendsto (fun count => score pts (poly ((List.range count).map params))) atTop
      (𝓝 (score pts (infPoly params))) := by
  have lim (low high : ℝ) : Tendsto (fun count =>
      det (poly ((List.range count).map params)) low high) atTop (𝓝 (det (infPoly params) low high)) :=
    ((poly_limit hs high).mul (poly_limit hs (-low))).sub
      ((poly_limit hs low).mul (poly_limit hs (-high)))
  exact ((lim pts.mid pts.hi).add (lim pts.lo pts.mid)).div (lim pts.lo pts.hi) hne

theorem score_anti (pts : Nodes) {first second : ℕ → ℝ}
    (ha : ∀ idx, Valid (first idx)) (hb : ∀ idx, Valid (second idx))
    (hle : ∀ idx, first idx ≤ second idx) (sa : Summable first) (sb : Summable second)
    (na : det (infPoly first) pts.lo pts.hi ≠ 0) (nb : det (infPoly second) pts.lo pts.hi ≠ 0) :
    score pts (infPoly second) ≤ score pts (infPoly first) := by
  apply le_of_tendsto_of_tendsto (score_limit pts sb nb) (score_limit pts sa na)
  filter_upwards with count
  simpa using score_list pts first second ha hb hle (List.range count) [] (by simp)

theorem infPoly_order {params : ℕ → ℝ} (valid : ∀ idx, Valid (params idx))
    (hs : Summable params) {low high : ℝ} (hl : -1 ≤ low) (hlt : low < high) :
    0 < infPoly params low ∧ infPoly params low < infPoly params high := by
  have logs (val : ℝ) : Summable (fun idx => Real.log (line (params idx) val)) :=
    Real.summable_log_one_add_of_summable (hs.mul_right val)
  have eq (val : ℝ) (hv : -1 ≤ val) : infPoly params val =
      Real.exp (∑' idx, Real.log (line (params idx) val)) :=
    (Real.rexp_tsum_eq_tprod (fun idx => line_pos (valid idx) hv) (logs val)).symm
  rw [eq low hl, eq high (hl.trans hlt.le)]
  have strict (idx : ℕ) := Real.log_lt_log (line_pos (valid idx) hl) (line_lt (valid idx) hlt)
  exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr ((logs low).tsum_lt_tsum
    (fun idx => (strict idx).le) (strict 0) (logs high))⟩

theorem det_ne (pts : Nodes) {params : ℕ → ℝ} (valid : ∀ idx, Valid (params idx))
    (hs : Summable params) : det (infPoly params) pts.lo pts.hi ≠ 0 := by
  have span := pts.left.trans pts.right
  have direct := infPoly_order valid hs pts.lower span
  have rev := infPoly_order valid hs (neg_le_neg pts.upper) (neg_lt_neg span)
  exact (OrderedEnds.det_pos (pts := pts) (fn := infPoly params)
    ⟨direct.1, direct.2, rev.1, rev.2⟩).ne'

end

end Annular

namespace Annular

noncomputable section

open VanDerPauw Real

def coupling (base : ℝ) := 2 * base / (1 + base ^ 2)

def roots (rad : ℝ) (idx : ℕ) := Real.sqrt rad * rad ^ idx

def coefficients (rad : ℝ) (idx : ℕ) := coupling (roots rad idx)

def node (val : ℝ) := Real.cos (2 * Real.pi * val)

theorem roots_valid {rad : ℝ} (hr : Valid rad) (idx : ℕ) : Valid (roots rad idx) := by
  have pos := hr.1
  have hs : Real.sqrt rad < 1 := by nlinarith [Real.sq_sqrt pos.le, hr.2]
  exact ⟨mul_pos (Real.sqrt_pos.mpr pos) (pow_pos pos idx),
    (mul_le_of_le_one_right (Real.sqrt_nonneg rad) (pow_le_one₀ pos.le hr.2.le (n := idx))).trans_lt hs⟩

theorem coefficients_valid {rad : ℝ} (hr : Valid rad) (idx : ℕ) : Valid (coefficients rad idx) := by
  obtain ⟨pos, small⟩ := roots_valid hr idx
  unfold coefficients coupling
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [sq_pos_of_pos (sub_pos.mpr small)]

theorem coefficients_mono {first second : ℝ} (ha : Valid first) (hb : Valid second)
    (hle : first ≤ second) (idx : ℕ) : coefficients first idx ≤ coefficients second idx := by
  have order : roots first idx ≤ roots second idx :=
    mul_le_mul (Real.sqrt_le_sqrt hle) (pow_le_pow_left₀ ha.1.le hle idx)
      (pow_nonneg ha.1.le _) (Real.sqrt_nonneg _)
  have prod := (mul_le_of_le_one_right (roots_valid ha idx).1.le (roots_valid hb idx).2.le).trans
    (roots_valid ha idx).2.le
  unfold coefficients coupling
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr prod)]

theorem coefficients_sum {rad : ℝ} (hr : Valid rad) : Summable (coefficients rad) := by
  refine Summable.of_nonneg_of_le (fun idx => (coefficients_valid hr idx).1.le) ?_
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (2 * Real.sqrt rad))
  intro idx
  unfold coefficients coupling
  rw [mul_assoc]
  exact div_le_self (mul_nonneg (by norm_num) (roots_valid hr idx).1.le)
    (le_add_of_nonneg_right (sq_nonneg _))

theorem node_lt {first second : ℝ} (sumPos : 0 < first + second) (sumLt : first + second < 1)
    (diffPos : 0 < first - second) (diffLt : first - second < 1) : node first < node second := by
  have sine (val : ℝ) (pos : 0 < val) (small : val < 1) : 0 < Real.sin (Real.pi * val) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos pos) (mul_lt_of_lt_one_right Real.pi_pos small)
  rw [← sub_neg, node, node, Real.cos_sub_cos,
    show (2 * Real.pi * first + 2 * Real.pi * second) / 2 = Real.pi * (first + second) by ring,
    show (2 * Real.pi * first - 2 * Real.pi * second) / 2 = Real.pi * (first - second) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sine _ sumPos sumLt))
    (sine _ diffPos diffLt)

def Addition : Prop := ∀ rad : ℝ, Valid rad → ∃ scale : ℝ, scale ≠ 0 ∧
  ∀ first second : ℝ, det (infPoly (coefficients rad)) (node first) (node second) =
    scale * G rad (first + second) * G rad (first - second)

theorem reduction (addition : Addition) : VanDerPauw.Monotonicity := by
  intro u₁ u₂ u₃ a₁ a₂ h₁ h₂ h₃ h₄ ha hab hb
  let first := (u₃ + u₂ - u₁) / 2
  let second := (u₃ - u₂ + u₁) / 2
  let third := (u₁ + u₂ - u₃) / 2
  have left : node first < node second := by apply node_lt <;> unfold first second <;> linarith
  have right : node second < node third := by apply node_lt <;> unfold second third <;> linarith
  let pts : Nodes := ⟨node first, node second, node third, Real.neg_one_le_cos _, left,
    right, Real.cos_le_one _⟩
  have eq (rad : ℝ) (hr : Valid rad) :
      score pts (infPoly (coefficients rad)) = response rad u₁ u₂ u₃ := by
    obtain ⟨scale, hn, formula⟩ := addition rad hr
    simp only [score, pts, formula, response,
      show first + second = u₃ by unfold first second; ring,
      show first - second = u₂ - u₁ by unfold first second; ring,
      show first + third = u₂ by unfold first third; ring,
      show first - third = u₃ - u₁ by unfold first third; ring,
      show second + third = u₁ by unfold second third; ring,
      show second - third = u₃ - u₂ by unfold second third; ring]
    rw [mul_assoc, mul_assoc scale, mul_assoc scale, ← mul_add, mul_div_mul_left _ _ hn, add_comm]
  have va : Valid a₁ := ⟨ha, hab.trans hb⟩
  have vb : Valid a₂ := ⟨ha.trans hab, hb⟩
  rw [← eq a₂ vb, ← eq a₁ va]
  exact score_anti pts (coefficients_valid va) (coefficients_valid vb)
    (coefficients_mono va vb hab.le) (coefficients_sum va) (coefficients_sum vb)
    (det_ne pts (coefficients_valid va) (coefficients_sum va))
    (det_ne pts (coefficients_valid vb) (coefficients_sum vb))

end

end Annular

namespace Annular

open Set Filter Topology Metric

noncomputable section

def band (rad : ℝ) := {val : ℂ | rad ^ 2 < ‖val‖ ∧ rad ^ 2 * ‖val‖ < 1}

theorem band_open (rad : ℝ) : IsOpen (band rad) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const)

theorem band_ne {rad : ℝ} {val : ℂ} (mem : val ∈ band rad) : val ≠ 0 :=
  norm_pos_iff.mp ((sq_nonneg rad).trans_lt mem.1)

theorem band_max {rad : ℝ} (hr : Valid rad) (fn : ℂ → ℂ)
    (diff : ∀ val ∈ band rad, DifferentiableAt ℂ fn val)
    (shift : ∀ val ∈ band rad, (rad : ℂ) ^ 2 * val ∈ band rad →
      fn ((rad : ℂ) ^ 2 * val) = fn val) :
    ∃ center ∈ band rad, ∀ᶠ val in 𝓝 center, fn val = fn center := by
  have pos := hr.1
  have small := hr.2
  have sq : rad ^ 2 < rad := by nlinarith
  let core := {val : ℂ | rad ≤ ‖val‖ ∧ rad * ‖val‖ ≤ 1}
  have incl : core ⊆ band rad := by
    intro val hv
    exact ⟨sq.trans_le hv.1, (mul_lt_mul_of_pos_right sq (pos.trans_le hv.1)).trans_le hv.2⟩
  have compact : IsCompact core := by
    apply (isCompact_closedBall (0 : ℂ) (1 / rad)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le (continuous_const.mul continuous_norm) continuous_const)
    · intro val hv
      rw [mem_closedBall, dist_zero_right, le_div_iff₀ pos, mul_comm]
      exact hv.2
  have one : (1 : ℂ) ∈ core := by simpa [core] using small.le
  obtain ⟨center, hc, best⟩ := compact.exists_isMaxOn ⟨1, one⟩
    (show ContinuousOn (norm ∘ fn) core from fun val hv =>
      (diff val (incl hv)).continuousAt.norm.continuousWithinAt)
  have near := (band_open rad).mem_nhds (incl hc)
  refine ⟨center, incl hc, Complex.eventually_eq_of_isLocalMax_norm
    (Filter.eventually_of_mem near diff) ?_⟩
  have scale (val : ℂ) : ‖(rad : ℂ) ^ 2 * val‖ = rad ^ 2 * ‖val‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  filter_upwards [near] with val hv
  change ‖fn val‖ ≤ ‖fn center‖
  rcases lt_or_ge ‖val‖ rad with low | lower
  · let src := val / (rad : ℂ) ^ 2
    have back : (rad : ℂ) ^ 2 * src = val := by
      unfold src
      exact mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pos.ne'))
    have normEq := scale src
    rw [back] at normEq
    have mem : src ∈ core := by
      constructor
      · apply small.le.trans
        exact le_of_mul_le_mul_left (by rw [mul_one, ← normEq]; exact hv.1.le) (sq_pos_of_pos pos)
      · apply le_of_mul_le_mul_left _ pos
        rw [← mul_assoc, ← pow_two, ← normEq, mul_one]
        exact low.le
    have eq := shift src (incl mem) (back.symm ▸ hv)
    rw [back] at eq
    rw [eq]
    exact best mem
  rcases le_or_gt (rad * ‖val‖) 1 with upper | high
  · exact best (show val ∈ core from ⟨lower, upper⟩)
  · have mem : (rad : ℂ) ^ 2 * val ∈ core := by
      change rad ≤ _ ∧ _ ≤ 1
      rw [scale]
      constructor
      · nlinarith [mul_lt_mul_of_pos_left high pos]
      · exact (mul_le_of_le_one_left (by positivity) small.le).trans hv.2.le
    rw [← shift val hv (incl mem)]
    exact best mem

end

end Annular

namespace Annular
open Set Filter Topology Metric
noncomputable section

def entireProd (params : ℕ → ℝ) (val : ℂ) := ∏' idx, (1 + (params idx : ℂ) * val)

theorem prod_diff {params : ℕ → ℝ} (hs : Summable params) :
    Differentiable ℂ (entireProd params) := by
  intro center
  let radius := ‖center‖ + 1
  have inside : center ∈ ball (0 : ℂ) radius := by simp [radius]
  have lim := Summable.hasProdLocallyUniformlyOn_nat_one_add
    (f := fun idx (val : ℂ) => (params idx : ℂ) * val)
    (isOpen_ball (x := (0 : ℂ)) (ε := radius)) (hs.norm.mul_right radius)
    (Eventually.of_forall (fun idx val hv => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (by simpa using (mem_ball.mp hv).le) (norm_nonneg _)))
    (fun idx => by fun_prop)
  unfold HasProdLocallyUniformlyOn at lim
  apply (lim.differentiableOn _ isOpen_ball).differentiableAt (isOpen_ball.mem_nhds inside)
  filter_upwards with terms
  fun_prop

def poch (rad : ℝ) (val : ℂ) := ∏' idx : ℕ, (1 + ((rad : ℂ) ^ idx) * (-val))

theorem poch_diff {rad : ℝ} (hr : Valid rad) : Differentiable ℂ (poch rad) := by
  have diff := (prod_diff (summable_geometric_of_lt_one hr.1.le hr.2)).comp
    (differentiable_id.neg : Differentiable ℂ (fun val : ℂ => -val))
  have eq : poch rad = (entireProd (fun idx => rad ^ idx)) ∘ (fun val : ℂ => -val) := by
    funext val
    simp only [poch, Function.comp_apply, entireProd, Complex.ofReal_pow]
  rw [eq]
  exact diff

theorem poch_sum {rad : ℝ} (hr : Valid rad) (val : ℂ) :
    Summable (fun idx : ℕ => ‖(rad : ℂ) ^ idx * (-val)‖) := by
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, norm_neg]
    using (summable_geometric_of_lt_one hr.1.le hr.2).mul_right ‖val‖

theorem poch_ne {rad : ℝ} (hr : Valid rad) {val : ℂ} (hv : ‖val‖ < 1) : poch rad val ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable _ (poch_sum hr val)
  intro idx eq
  have sm : ‖(rad : ℂ) ^ idx * (-val)‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)).trans_lt hv
  rw [show (rad : ℂ) ^ idx * (-val) = -1 by linear_combination eq, norm_neg, norm_one] at sm
  exact lt_irrefl _ sm

theorem poch_step {rad : ℝ} (hr : Valid rad) (val : ℂ) :
    poch rad val = (1 - val) * poch rad (rad * val) := by
  have tail := (multipliable_one_add_of_summable (poch_sum hr (rad * val))).hasProd
  have eq (idx : ℕ) : 1 + (rad : ℂ) ^ idx * (-(rad * val)) =
      1 + (rad : ℂ) ^ (idx + 1) * (-val) := by ring
  simp_rw [eq] at tail
  simpa only [pow_zero, one_mul, sub_eq_add_neg, poch, eq] using
    (HasProd.zero_mul (f := fun idx : ℕ => 1 + (rad : ℂ) ^ idx * (-val)) tail).tprod_eq

def theta (rad : ℝ) (val : ℂ) := poch rad val * poch rad (rad / val)

theorem theta_shift {rad : ℝ} (hr : Valid rad) {val : ℂ} (hv : val ≠ 0) :
    theta rad (rad * val) = -theta rad val / val := by
  have hn := Complex.ofReal_ne_zero.mpr hr.1.ne'
  unfold theta
  rw [show (rad : ℂ) / (rad * val) = 1 / val by field_simp, poch_step hr (1 / val),
    poch_step hr val, show (rad : ℂ) * (1 / val) = rad / val by ring]
  field_simp
  ring

def jouk (val : ℂ) := (val + val⁻¹) / 2

def remProd (rad : ℝ) (val : ℂ) := poch rad (rad * val) * poch rad (rad / val)

theorem theta_split {rad : ℝ} (hr : Valid rad) (val : ℂ) :
    theta rad val = (1 - val) * remProd rad val := by
  unfold theta remProd
  rw [poch_step hr val, mul_assoc]

theorem square_valid {rad : ℝ} (hr : Valid rad) : Valid (rad ^ 2) :=
  ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩

def residual (rad : ℝ) (unit val : ℂ) :=
  remProd (rad ^ 2) (val * unit) * remProd (rad ^ 2) (val / unit)

def kernel (rad : ℝ) (unit val : ℂ) := (jouk val - jouk unit) * residual rad unit val

theorem kernel_theta {rad : ℝ} (hr : Valid rad) {unit val : ℂ} (hu : unit ≠ 0) (hv : val ≠ 0) :
    kernel rad unit val = theta (rad ^ 2) (val * unit) * theta (rad ^ 2) (val / unit) / (2 * val) := by
  rw [theta_split (square_valid hr), theta_split (square_valid hr)]
  unfold kernel residual jouk
  field_simp
  ring

theorem kernel_shift {rad : ℝ} (hr : Valid rad) {unit val : ℂ} (hu : unit ≠ 0) (hv : val ≠ 0) :
    kernel rad unit ((rad : ℂ) ^ 2 * val) = kernel rad unit val / ((rad : ℂ) ^ 2 * val ^ 2) := by
  have hn := Complex.ofReal_ne_zero.mpr hr.1.ne'
  rw [kernel_theta hr hu (mul_ne_zero (pow_ne_zero _ hn) hv), kernel_theta hr hu hv,
    mul_assoc ((rad : ℂ) ^ 2) val unit, mul_div_assoc ((rad : ℂ) ^ 2) val unit, ← Complex.ofReal_pow,
    theta_shift (square_valid hr) (mul_ne_zero hv hu), theta_shift (square_valid hr) (div_ne_zero hv hu),
    Complex.ofReal_pow]
  field_simp

end
end Annular

namespace Annular
open Filter Topology Set
noncomputable section

theorem rem_ne {rad : ℝ} (hr : Valid rad) {val : ℂ} (hv : val ∈ band rad) :
    remProd (rad ^ 2) val ≠ 0 := by
  have pos := norm_pos_iff.mpr (band_ne hv)
  apply mul_ne_zero <;> apply poch_ne (square_valid hr)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hv.2
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      div_lt_iff₀ pos, one_mul]
    exact hv.1

theorem residual_ne {rad : ℝ} (hr : Valid rad) {val unit : ℂ} (hu : ‖unit‖ = 1)
    (hv : val ∈ band rad) : residual rad unit val ≠ 0 := by
  apply mul_ne_zero <;> apply rem_ne hr <;>
    simpa only [band, mem_ofPred_eq, norm_mul, norm_div, hu, mul_one, div_one] using hv

theorem residual_diff {rad : ℝ} (hr : Valid rad) {val unit : ℂ} (hu : unit ≠ 0)
    (hv : val ≠ 0) : DifferentiableAt ℂ (residual rad unit) val := by
  have diff := poch_diff (square_valid hr)
  unfold residual remProd
  fun_prop (disch := simp [hu, hv])

theorem kernel_off {rad : ℝ} (hr : Valid rad) {val unit : ℂ} (hu : ‖unit‖ = 1)
    (hv : val ∈ band rad) (high : 1 < ‖val‖) : kernel rad unit val ≠ 0 := by
  have un : unit ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have vn := band_ne hv
  have factor : (jouk val - jouk unit) * (2 * val) = (1 - val * unit) * (1 - val / unit) := by
    unfold jouk
    field_simp
    ring
  apply mul_ne_zero _ (residual_ne hr hu hv)
  intro eq
  rw [eq, zero_mul] at factor
  rcases mul_eq_zero.mp factor.symm with lhs | rhs
  · have bad := congrArg norm (sub_eq_zero.mp lhs)
    rw [norm_one, norm_mul, hu, mul_one] at bad
    exact high.ne bad
  · have bad := congrArg norm (sub_eq_zero.mp rhs)
    rw [norm_one, norm_div, hu, div_one] at bad
    exact high.ne bad

theorem rigidity {rad : ℝ} (hr : Valid rad) {unit : ℂ} (hu : ‖unit‖ = 1)
    (num : ℂ → ℂ) (diff : Differentiable ℂ num) (zero : num (jouk unit) = 0)
    (shift : ∀ val : ℂ, val ≠ 0 → num (jouk ((rad : ℂ) ^ 2 * val)) =
      num (jouk val) / ((rad : ℂ) ^ 2 * val ^ 2)) :
    ∃ scale : ℂ, ∀ val : ℂ, val ≠ 0 → num (jouk val) = scale * kernel rad unit val := by
  have un : unit ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have rn := Complex.ofReal_ne_zero.mpr hr.1.ne'
  let ratio (val : ℂ) := dslope num (jouk unit) (jouk val) / residual rad unit val
  have dsl : Differentiable ℂ (dslope num (jouk unit)) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (univ_mem)]
    exact diff.differentiableOn
  have dr (val : ℂ) (hv : val ∈ band rad) : DifferentiableAt ℂ ratio val := by
    have vn := band_ne hv
    exact ((dsl _).comp val (show DifferentiableAt ℂ jouk val by unfold jouk; fun_prop)).div
      (residual_diff hr un vn) (residual_ne hr hu hv)
  have relate (val : ℂ) (hv : val ∈ band rad) : num (jouk val) = ratio val * kernel rad unit val := by
    have h := sub_smul_dslope num (jouk unit) (jouk val)
    rw [smul_eq_mul, zero, sub_zero] at h
    have ne := residual_ne hr hu hv
    unfold ratio kernel
    rw [← h]
    field_simp
  have periodic (val : ℂ) (hv : val ∈ band rad) (hw : (rad : ℂ) ^ 2 * val ∈ band rad) :
      ratio ((rad : ℂ) ^ 2 * val) = ratio val := by
    have vn := band_ne hv
    have high := hw.1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] at high
    have kn := kernel_off hr hu hv (lt_of_mul_lt_mul_left
      (show rad ^ 2 * 1 < rad ^ 2 * ‖val‖ by simpa using high) (sq_nonneg _))
    have eq := shift val vn
    rw [relate _ hw, relate _ hv, kernel_shift hr un vn, ← mul_div_assoc] at eq
    exact mul_right_cancel₀ kn ((div_left_inj' (mul_ne_zero (pow_ne_zero _ rn)
      (pow_ne_zero _ vn))).mp eq)
  obtain ⟨center, hc, localEq⟩ := band_max hr ratio dr periodic
  let lhs (arg : ℂ) := num (jouk (Complex.exp arg))
  let rhs (arg : ℂ) := ratio center * kernel rad unit (Complex.exp arg)
  have dl : Differentiable ℂ lhs := by
    unfold lhs jouk
    intro arg
    fun_prop (disch := exact Complex.exp_ne_zero _)
  have dh : Differentiable ℂ rhs := by
    intro arg
    have rd := (residual_diff hr un (Complex.exp_ne_zero arg)).comp arg (Complex.differentiableAt_exp)
    unfold rhs kernel jouk
    apply DifferentiableAt.const_mul
    exact DifferentiableAt.mul (by fun_prop (disch := exact Complex.exp_ne_zero _)) rd
  have near : lhs =ᶠ[𝓝 (Complex.log center)] rhs := by
    have tr : Tendsto Complex.exp (𝓝 (Complex.log center)) (𝓝 center) := by
      simpa only [Complex.exp_log (band_ne hc)] using
        (Complex.continuous_exp.tendsto (Complex.log center))
    filter_upwards [tr.eventually localEq, tr.eventually ((band_open rad).eventually_mem hc)]
      with arg eq mem
    unfold lhs rhs
    rw [relate _ mem, eq]
  have allEq := (dl.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (dh.differentiableOn.analyticOnNhd isOpen_univ) near
  refine ⟨ratio center, fun val vn => ?_⟩
  simpa only [lhs, rhs, Complex.exp_log vn] using congrFun allEq (Complex.log val)

end
end Annular

namespace Annular
noncomputable section

def seq (rad base : ℝ) (idx : ℕ) := coupling (base * rad ^ idx)
def normal (rad base : ℝ) := poch (rad ^ 2) (-(base : ℂ) ^ 2)

theorem normal_ne {rad base : ℝ} (hr : Valid rad) (hb : Valid base) : normal rad base ≠ 0 := by
  apply poch_ne (square_valid hr)
  rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb.1]
  exact (square_valid hb).2

theorem seq_sum {rad base : ℝ} (hr : Valid rad) (hb : Valid base) : Summable (seq rad base) := by
  have hp := hb.1
  have rp := hr.1
  refine Summable.of_nonneg_of_le (fun idx => ?_) ?_
    ((summable_geometric_of_lt_one rp.le hr.2).mul_left (2 * base))
  · unfold seq coupling
    positivity
  · intro idx
    unfold seq coupling
    rw [mul_assoc]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

theorem factors {rad base : ℝ} (hr : Valid rad) (hb : Valid base) {val : ℂ} (hv : val ≠ 0) :
    poch rad (base * val) * poch rad (base / val) =
      normal rad base * entireProd (seq rad base) (-jouk val) := by
  have terms := Complex.summable_ofReal.mpr (seq_sum hr hb)
  unfold normal poch entireProd
  rw [← (multipliable_one_add_of_summable (poch_sum hr (base * val))).tprod_mul
      (multipliable_one_add_of_summable (poch_sum hr (base / val))),
    ← (multipliable_one_add_of_summable (poch_sum (square_valid hr) (-(base : ℂ) ^ 2))).tprod_mul
      (Complex.multipliable_one_add_of_summable (terms.mul_right (-jouk val)))]
  apply tprod_congr
  intro idx
  have hn : (1 : ℂ) + ((base : ℂ) * (rad : ℂ) ^ idx) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + (base * rad ^ idx) ^ 2 ≠ 0 by positivity)
  unfold seq coupling jouk
  push_cast
  rw [← pow_mul, Nat.mul_comm 2 idx, pow_mul]
  rw [show 1 + ((rad : ℂ) ^ idx) ^ 2 * (- -(base : ℂ) ^ 2) =
      1 + ((base : ℂ) * (rad : ℂ) ^ idx) ^ 2 by ring,
    mul_add (1 + ((base : ℂ) * (rad : ℂ) ^ idx) ^ 2), ← mul_assoc, mul_div_cancel₀ _ hn]
  field_simp
  ring

theorem link_theta {rad : ℝ} (hr : Valid rad) {val : ℂ} (hv : val ≠ 0) :
    theta rad (Real.sqrt rad * val) =
      normal rad (Real.sqrt rad) * entireProd (coefficients rad) (-jouk val) := by
  have hb : Valid (Real.sqrt rad) := by simpa [roots] using roots_valid hr 0
  have hn := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have eq : (Real.sqrt rad : ℂ) ^ 2 = rad := by exact_mod_cast Real.sq_sqrt hr.1.le
  unfold theta
  rw [show (rad : ℂ) / (Real.sqrt rad * val) = Real.sqrt rad / val by field_simp; exact eq.symm]
  exact factors hr hb hv

theorem neg_shift {rad : ℝ} (hr : Valid rad) {val : ℂ} (hv : val ≠ 0) :
    entireProd (coefficients rad) (-jouk ((rad : ℂ) ^ 2 * val)) =
      entireProd (coefficients rad) (-jouk val) / ((rad : ℂ) ^ 2 * val ^ 2) := by
  have hb : Valid (Real.sqrt rad) := by simpa [roots] using roots_valid hr 0
  have hn := Complex.ofReal_ne_zero.mpr hb.1.ne'
  have rn := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have eq : (Real.sqrt rad : ℂ) ^ 2 = rad := by exact_mod_cast Real.sq_sqrt hr.1.le
  apply mul_left_cancel₀ (normal_ne hr hb)
  rw [← link_theta hr (mul_ne_zero (pow_ne_zero _ rn) hv), ← mul_div_assoc, ← link_theta hr hv,
    show (Real.sqrt rad : ℂ) * ((rad : ℂ) ^ 2 * val) =
      rad * (rad * ((Real.sqrt rad : ℂ) * val)) by ring,
    theta_shift hr (mul_ne_zero rn (mul_ne_zero hn hv)), theta_shift hr (mul_ne_zero hn hv)]
  field_simp
  rw [eq]
  ring

theorem pas_shift {rad : ℝ} (hr : Valid rad) {val : ℂ} (hv : val ≠ 0) :
    entireProd (coefficients rad) (jouk ((rad : ℂ) ^ 2 * val)) =
      entireProd (coefficients rad) (jouk val) / ((rad : ℂ) ^ 2 * val ^ 2) := by
  have flip (arg : ℂ) : -jouk (-arg) = jouk arg := by unfold jouk; rw [inv_neg]; ring
  simpa only [mul_neg, flip, neg_sq] using neg_shift hr (neg_ne_zero.mpr hv)

def numFn (rad : ℝ) (unit arg : ℂ) :=
  entireProd (coefficients rad) (jouk unit) * entireProd (coefficients rad) (-arg) -
  entireProd (coefficients rad) arg * entireProd (coefficients rad) (-jouk unit)

theorem num_shift {rad : ℝ} (hr : Valid rad) (unit val : ℂ) (hv : val ≠ 0) :
    numFn rad unit (jouk ((rad : ℂ) ^ 2 * val)) =
      numFn rad unit (jouk val) / ((rad : ℂ) ^ 2 * val ^ 2) := by
  unfold numFn
  rw [neg_shift hr hv, pas_shift hr hv]
  ring

end
end Annular

namespace Annular
open VanDerPauw
noncomputable section

def phase (angle : ℝ) := Complex.exp ((↑(2 * Real.pi * angle) : ℂ) * Complex.I)

theorem phase_norm (angle : ℝ) : ‖phase angle‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_ne (angle : ℝ) : phase angle ≠ 0 := Complex.exp_ne_zero _

theorem phase_add (first second : ℝ) : phase (first + second) = phase first * phase second := by
  unfold phase
  rw [← Complex.exp_add, mul_add, Complex.ofReal_add, add_mul]

theorem phase_sub (first second : ℝ) : phase (first - second) = phase first / phase second := by
  unfold phase
  rw [← Complex.exp_sub, mul_sub, Complex.ofReal_sub, sub_mul]

theorem phase_jouk (angle : ℝ) : jouk (phase angle) = (node angle : ℂ) := by
  unfold jouk phase node
  rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]

theorem cast_prod {params : ℕ → ℝ} (hs : Summable params) (val : ℝ) :
    entireProd params (val : ℂ) = (infPoly params val : ℂ) := by
  have eq := (Real.multipliable_one_add_of_summable (hs.mul_right val)).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, entireProd, infPoly, line] using eq.symm

theorem phase_num {rad : ℝ} (hr : Valid rad) (first second : ℝ) :
    numFn rad (phase second) (jouk (phase first)) =
      (det (infPoly (coefficients rad)) (node first) (node second) : ℂ) := by
  unfold numFn det
  simp only [phase_jouk, ← Complex.ofReal_neg, cast_prod (coefficients_sum hr),
    Complex.ofReal_sub, Complex.ofReal_mul]

theorem g_factor (rad angle : ℝ) : G rad angle = Real.sin (Real.pi * angle) *
    infPoly (seq (rad ^ 2) (rad ^ 2)) (-node angle) := by
  unfold G infPoly
  congr 1
  apply tprod_congr
  intro idx
  unfold seq coupling line node
  rw [pow_mul rad 2 (idx + 1), pow_succ, mul_comm ((rad ^ 2) ^ idx),
    show rad ^ (4 * (idx + 1)) = (rad ^ 2 * (rad ^ 2) ^ idx) ^ 2 by ring]
  ring

theorem phase_rem {rad : ℝ} (hr : Valid rad) (angle : ℝ) :
    remProd (rad ^ 2) (phase angle) = normal (rad ^ 2) (rad ^ 2) *
      (infPoly (seq (rad ^ 2) (rad ^ 2)) (-node angle) : ℂ) := by
  unfold remProd
  rw [factors (square_valid hr) (square_valid hr) (phase_ne angle), phase_jouk,
    ← Complex.ofReal_neg, cast_prod (seq_sum (square_valid hr) (square_valid hr))]

theorem phase_kernel {rad : ℝ} (hr : Valid rad) (first second : ℝ) :
    kernel rad (phase second) (phase first) =
      (-2 * normal (rad ^ 2) (rad ^ 2) ^ 2) *
        ((G rad (first + second) * G rad (first - second) : ℝ) : ℂ) := by
  have sub : node first - node second = -2 * Real.sin (Real.pi * (first + second)) *
      Real.sin (Real.pi * (first - second)) := by
    unfold node
    rw [Real.cos_sub_cos,
      show (2 * Real.pi * first + 2 * Real.pi * second) / 2 = Real.pi * (first + second) by ring,
      show (2 * Real.pi * first - 2 * Real.pi * second) / 2 = Real.pi * (first - second) by ring]
  unfold kernel residual
  rw [phase_jouk, phase_jouk, ← Complex.ofReal_sub, sub, ← phase_add, ← phase_sub,
    phase_rem hr, phase_rem hr, g_factor, g_factor]
  push_cast
  ring

theorem fixed_scale {rad : ℝ} (hr : Valid rad) (second : ℝ) :
    ∃ scalar : ℝ, ∀ first : ℝ, det (infPoly (coefficients rad)) (node first) (node second) =
      scalar * G rad (first + second) * G rad (first - second) := by
  have diff : Differentiable ℂ (numFn rad (phase second)) := by
    have ent := prod_diff (coefficients_sum hr)
    unfold numFn
    fun_prop
  obtain ⟨scale, eq⟩ := rigidity hr (phase_norm second) (numFn rad (phase second)) diff
    (by unfold numFn; ring) (num_shift hr (phase second))
  refine ⟨(scale * (-2 * normal (rad ^ 2) (rad ^ 2) ^ 2)).re, fun first => ?_⟩
  have val := eq (phase first) (phase_ne first)
  rw [phase_num hr, phase_kernel hr, ← mul_assoc] at val
  rw [mul_assoc]
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    using congrArg Complex.re val

theorem det_swap (fn : ℝ → ℝ) (first second : ℝ) : det fn first second = -det fn second first := by
  unfold det
  ring

theorem det_nodes {rad : ℝ} (hr : Valid rad) {first second : ℝ} (hne : node first ≠ node second) :
    det (infPoly (coefficients rad)) (node first) (node second) ≠ 0 := by
  have ordered (low high : ℝ) (hlt : node low < node high) :
      det (infPoly (coefficients rad)) (node low) (node high) ≠ 0 := by
    let pts : Nodes := ⟨node low, (node low + node high) / 2, node high,
      Real.neg_one_le_cos _, by linarith, by linarith, Real.cos_le_one _⟩
    exact det_ne pts (coefficients_valid hr) (coefficients_sum hr)
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact ordered _ _ lt
  · rw [det_swap]
    exact neg_ne_zero.mpr (ordered _ _ gt)

theorem g_odd (rad angle : ℝ) : G rad (-angle) = -G rad angle := by
  simp [G, mul_neg, Real.sin_neg, Real.cos_neg]

theorem addition : Addition := by
  intro rad hr
  choose scale formula using fixed_scale hr
  have distinct : node 0 ≠ node (1 / 2) := by
    unfold node
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi, mul_zero, Real.cos_zero]
    norm_num
  have compare (first second : ℝ) (hne : node first ≠ node second) :
      scale first = scale second := by
    have nz := det_nodes hr hne
    have eq := det_swap (infPoly (coefficients rad)) (node first) (node second)
    rw [formula second first, formula first second, add_comm second first,
      show second - first = -(first - second) by ring, g_odd] at eq
    rw [formula second first, mul_assoc] at nz
    apply mul_right_cancel₀ (right_ne_zero_of_mul nz)
    linarith only [eq]
  have same (angle : ℝ) : scale angle = scale 0 := by
    by_cases hn : node angle = node 0
    · exact (compare angle (1 / 2) (hn ▸ distinct)).trans (compare 0 (1 / 2) distinct).symm
    · exact compare angle 0 hn
  have nz := det_nodes hr (Ne.symm distinct)
  rw [formula 0 (1 / 2)] at nz
  refine ⟨scale 0, left_ne_zero_of_mul (left_ne_zero_of_mul nz), fun first second => ?_⟩
  rw [formula second first, same second]

end
end Annular

theorem submittedProof : VanDerPauw.Monotonicity := Annular.reduction Annular.addition
