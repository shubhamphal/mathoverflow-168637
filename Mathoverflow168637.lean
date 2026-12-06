module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Mixing time for dimers on the square-octagon graph

James Propp (MathOverflow 168637, 2014) asked for a proof that the unweighted face-rotation chain on
dimer covers of finite subgraphs of the `(4, 8^2)` square-octagon graph mixes in time exponential in
`n` (also resolving the unweighted open case of Bhakta and Randall, 2016/2017). On induced `n × n`
grids `sqOctGrid n` (`n ≥ 2`), six-vertex heights, Kasteleyn-Schur boundary kernel asymptotics, and
determinant minor bounds prove `O((99 / 100)^n)` conductance and `Ω((100 / 99)^n)` mixing time.
-/

@[expose] public section

namespace Mathoverflow168637

/-- Vertex predicate of the `(4, 8^2)` square-octagon lattice in `ℕ × ℕ`. -/
abbrev IsSqOctCoord (p : ℕ × ℕ) : Prop :=
  (p.1 % 3 = 0 ∧ p.2 % 3 ≠ 0) ∨ (p.1 % 3 ≠ 0 ∧ p.2 % 3 = 0)

/-- Vertex type of the canonical `n × n` induced square-octagon grid in `[0, 3n]^2`. -/
abbrev GridVertex (n : ℕ) : Type :=
  {p : Fin (3 * n + 1) × Fin (3 * n + 1) // IsSqOctCoord (p.1.1, p.2.1)}

/-- Adjacency on `sqOctGrid n`: distinct lattice vertices at `ℓ_∞` distance `1`. -/
abbrev GridAdj (n : ℕ) (u v : GridVertex n) : Prop :=
  u ≠ v ∧ max (u.1.1.1 - v.1.1.1) (v.1.1.1 - u.1.1.1) ≤ 1 ∧
    max (u.1.2.1 - v.1.2.1) (v.1.2.1 - u.1.2.1) ≤ 1

/-- Canonical `n × n` finite induced subgraph of the `(4, 8^2)` square-octagon lattice. -/
abbrev sqOctGrid (n : ℕ) : SimpleGraph (GridVertex n) where
  Adj := GridAdj n
  symm := ⟨fun u v h => ⟨h.1.symm,
    max_comm (v.1.1.1 - u.1.1.1) (u.1.1.1 - v.1.1.1) ▸ h.2.1,
    max_comm (v.1.2.1 - u.1.2.1) (u.1.2.1 - v.1.2.1) ▸ h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Dimer-cover (perfect-matching) predicate on `sqOctGrid n`. -/
abbrev IsDimerCover (n : ℕ) (M : Finset (Sym2 (GridVertex n))) : Prop :=
  (∀ e ∈ M, ∃ u v : GridVertex n, (sqOctGrid n).Adj u v ∧ e = s(u, v)) ∧
    ∀ v : GridVertex n, ({e ∈ M | v ∈ e}).card = 1

/-- State space of dimer covers (perfect matchings) of `sqOctGrid n`. -/
abbrev DimerCover (n : ℕ) : Type :=
  {M : Finset (Sym2 (GridVertex n)) // IsDimerCover n M}

/-- Bounded faces of `sqOctGrid n`: `n^2` octagons and `(n - 1)^2` interior squares. -/
abbrev GridFace (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ (Fin (n - 1) × Fin (n - 1))

/-- Vertex set of a bounded face `f` of `sqOctGrid n`. -/
def faceVertices (n : ℕ) (f : GridFace n) : Finset (GridVertex n) :=
  match f with
  | Sum.inl ij =>
      {v : GridVertex n |
        3 * ij.1.1 ≤ v.1.1.1 ∧ v.1.1.1 ≤ 3 * ij.1.1 + 3 ∧
          3 * ij.2.1 ≤ v.1.2.1 ∧ v.1.2.1 ≤ 3 * ij.2.1 + 3}
  | Sum.inr uv =>
      {v : GridVertex n |
        ((v.1.1.1 : ℤ) - 3 * ((uv.1.1 : ℤ) + 1)).natAbs +
          ((v.1.2.1 : ℤ) - 3 * ((uv.2.1 : ℤ) + 1)).natAbs = 1}

/-- Cycle edges of a bounded face `f` of `sqOctGrid n`. -/
def faceEdges (n : ℕ) (f : GridFace n) : Finset (Sym2 (GridVertex n)) :=
  (faceVertices n f).biUnion fun u =>
    ({v ∈ faceVertices n f | GridAdj n u v}).image fun v => s(u, v)

/-- Deterministic face rotation of `M` around `f` when `f` is alternating, else `M`. -/
def rotateFace (n : ℕ) (f : GridFace n)
    (M : Finset (Sym2 (GridVertex n))) : Finset (Sym2 (GridVertex n)) :=
  if ∀ u ∈ faceVertices n f, ∃ v ∈ faceVertices n f, s(u, v) ∈ M then
    symmDiff M (faceEdges n f)
  else
    M

/-- One-step transition kernel of the uniform face-rotation chain on `DimerCover n`. -/
noncomputable def faceFlipStep (n : ℕ) (M M' : DimerCover n) : ℝ :=
  ((Finset.univ.filter fun f : GridFace n => rotateFace n f M.1 = M'.1).card : ℝ) /
    (Fintype.card (GridFace n) : ℝ)

/-- `t`-step transition kernel of the uniform face-rotation chain on `DimerCover n`. -/
noncomputable def faceFlipPow (n : ℕ) : ℕ → DimerCover n → DimerCover n → ℝ
  | 0, M, M' => if M = M' then 1 else 0
  | t + 1, M, M' => ∑ K : DimerCover n, faceFlipPow n t M K * faceFlipStep n K M'

/-- Uniform probability weight `|DimerCover n|⁻¹` on `DimerCover n`. -/
noncomputable def uniformDimer (n : ℕ) : ℝ :=
  (Fintype.card (DimerCover n) : ℝ)⁻¹

/-- Total variation distance `(1 / 2) * ∑_M |μ(M) - ν(M)|` on `DimerCover n`. -/
noncomputable def dimerTVDist (n : ℕ) (μ ν : DimerCover n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ M : DimerCover n, |μ M - ν M|

/-- Worst-case `ε`-mixing time of the uniform face-rotation chain on `DimerCover n`. -/
noncomputable def dimerMixingTime (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | ∀ M : DimerCover n,
    dimerTVDist n (faceFlipPow n t M) (fun _ => uniformDimer n) ≤ ε}

/-- Set conductance `Q(S, Sᶜ) / π(S)` of `S ⊆ DimerCover n` under `faceFlipStep n`. -/
noncomputable def gridSetConductance (n : ℕ) (S : Finset (DimerCover n)) : ℝ :=
  (∑ M ∈ S, ∑ M' : DimerCover n,
    if M'.1 ∈ S.image Subtype.val then 0 else faceFlipStep n M M') / (S.card : ℝ)

section
open Finset Equiv
open Matrix (col_apply det_apply det_diagonal det_mul det_reindex_self diagonal diagonal_apply
 fromBlocks mulVec mulVec_add mulVec_mulVec mulVec_single_one mul_apply nonsing_inv_mul of of_apply
 one_apply one_mulVec reindex transpose_apply vecMul)
open Nat (cast_nonneg cast_ofNat cast_pos cast_zero div_eq_of_lt div_eq_zero_iff le_of_succ_le
 lt_succ_self mod_add_mod mod_mod_of_dvd mod_self mul_add_div mul_add_mod mul_mod zero_mod)
open List (foldr mem_cons_of_mem mem_cons_self not_mem_nil sum_nil)
open Bool (false_ne_true)
open Sym2 (eq_iff eq_swap mem_iff mem_mk_left)
open Sum (inl inr)
open Fin (ext_iff snoc_castSucc snoc_last val_one val_two val_zero)
open Int (emod_eq_of_lt toNat_of_nonneg)
open Function (Injective comp_apply)
open Fintype (bijective_iff_injective_and_card card_coe sum_equiv sum_prod_type)
open Prod (fst snd)
open Filter (Tendsto atTop)
open Pi (single single_apply single_eq_of_ne)
open Summable (of_nonneg_of_le tsum_le_tsum)
private abbrev D_ := DimerCover
private abbrev V_ := GridVertex
private abbrev F_ := GridFace
private abbrev R_ := rotateFace
private abbrev G_ := sqOctGrid
private lemma C_ {ι α : Type*} [AddCommMonoid α] {s : Finset ι} {f g : ι → α}
 (h : ∀ x ∈ s, f x = g x) : ∑ x ∈ s, f x = ∑ x ∈ s, g x := sum_congr rfl h
private lemma P_ {a : ℝ} (h : 0 ≤ a) (m : ℕ) : 0 ≤ a ^ m := pow_nonneg h m
private lemma K_ {a b : ℝ} (h : 0 ≤ a) (k : a ≤ b) (m : ℕ) : a ^ m ≤ b ^ m :=
 pow_le_pow_left₀ h k m
private lemma T_ {r : ℝ} (h : 0 ≤ r) (k : r < 1) : Summable (fun m : ℕ => r ^ m) :=
 summable_geometric_of_lt_one h k
private lemma M_ {a b : ℕ} (c : ℕ) (h : a ≤ b) : a * c ≤ b * c := Nat.mul_le_mul_right c h
private lemma k_ (a : ℕ) {b : ℕ} (h : 0 < b) : a % b < b := Nat.mod_lt a h
private lemma h_ (a b : ℕ) : b * (a / b) + a % b = a := Nat.div_add_mod a b
private lemma L_ {ι α : Type*} [AddCommMonoid α] [Preorder α] [AddLeftMono α]
 {s : Finset ι} {f g : ι → α} (h : ∀ i ∈ s, f i ≤ g i) :
 ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := sum_le_sum h
private lemma N_ (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private lemma Z_ {a : ℝ} (h : 0 ≤ a) (z : ℤ) : 0 ≤ a ^ z := zpow_nonneg h z
private lemma H_ {α : Type*} [Preorder α] {a b : α} (h : a = b) : a ≤ b := le_of_eq h
private lemma X_ {α β : Type*} [DecidableEq β] (f : α → β) {s : Finset α} {a : α}
 (h : a ∈ s) : f a ∈ s.image f := mem_image_of_mem f h
private lemma f_ {m : ℕ} {a b : Fin m} (h : a.1 = b.1) : a = b := Fin.ext h
private lemma s_ {α : Sort _} {p : α → Prop} {a b : Subtype p} (h : a.1 = b.1) : a = b :=
 Subtype.ext h
private lemma p_ {α β : Type*} {a b : α × β} (h : a.1 = b.1) (k : a.2 = b.2) : a = b := Prod.ext h k
private abbrev c_ := @congrArg
private abbrev j_ := @Nat.add_mod_right
private abbrev q_ := @Nat.div_lt_of_lt_mul
private abbrev qa := @Bool.false_eq_true
private abbrev qb := @smul_eq_mul
private abbrev qc := @sum_add_distrib
private abbrev qd := @sum_sub_distrib
private abbrev qe := @zpow_natCast
private abbrev qf := @apply_symm_apply
private abbrev qg := @transpose_apply
private abbrev qh := @sum_eq_zero
private abbrev qi := @add_sum_erase
private abbrev qj := @List.sum_cons
private abbrev ql := @List.map_cons
private abbrev qm := @List.map_nil
private abbrev qn := @Matrix.smul_apply
private abbrev qo := @Fintype.card_fin
private abbrev qp := @mem_singleton
private abbrev qq := @mem_symmDiff
private abbrev qr := @abs_sum_le_sum_abs
private abbrev qs := @exists_ne_zero_of_sum_ne_zero
private abbrev qt := @right_ne_zero_of_mul
private abbrev qw := @left_ne_zero_of_mul
private abbrev qx := @Matrix.mul_assoc
private abbrev qy := @Subtype.val
private abbrev qz := @Nat.add_mul_mod_self_right
private abbrev xa := @Nat.add_mul_div_right
private abbrev xb := @single_eq_of_ne
private abbrev xc := @snoc_castSucc
private abbrev xd := @bijective_iff_injective_and_card
private abbrev xe := @summable_geometric_of_lt_one
private abbrev xf := @tsum_geometric_of_lt_one
private abbrev xg := @eq_swap
private abbrev xh := @sum_filter_add_sum_filter_not
private abbrev xj := @card_le_card_of_injOn
private abbrev xk := @card_image_of_injective
private abbrev xl := @card_filter_add_card_filter_not
private noncomputable abbrev xm := @faceFlipPow
private abbrev xn (n : ℕ) := Fin (4 * (n - 1))
private abbrev xo (n : ℕ) := Fin (2 * (n - 1))
private abbrev xp (n : ℕ) := Fin (4 * n)
private abbrev xq (n : ℕ) := Sym2 (GridVertex n)
private abbrev xr (n : ℕ) := Finset (xq n)
private abbrev xt (n : ℕ) := Finset (xo n)
private abbrev xu (r : ℕ) := Finset (Fin r)
private lemma m_ {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α}
 (h : a ∈ s.filter p) : a ∈ s ∧ p a := mem_filter.mp h
private lemma n_ {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α}
 (h : a ∈ s ∧ p a) : a ∈ s.filter p := mem_filter.mpr h
private abbrev u_ {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] : Finset α :=
 univ.filter p
private abbrev W_ := faceVertices
private noncomputable abbrev S_ := faceFlipStep
private noncomputable abbrev Y_ := uniformDimer
private noncomputable def xv {α : Type*} {s t : Finset α} (h : s.card = t.card) :
 ↥s ≃ ↥t := Fintype.equivOfCardEq ((card_coe s).trans (h.trans (card_coe t).symm))
private lemma xw {m : ℕ} {a b : Fin m} (h : a = b) : a.1 = b.1 := congrArg Fin.val h
private lemma xx {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] {x : α} :
 x ∈ filter p univ ↔ p x := ⟨fun h => (m_ h).2, fun h => n_ ⟨mem_univ x, h⟩⟩
private lemma xy {ι α : Type*} [NonAssocSemiring α] {s : Finset ι} {a : α} :
 ∑ _ ∈ s, a = (s.card : α) * a := by rw [sum_const, nsmul_eq_mul]
private lemma xz {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] {x : α}
 (h : p x) : x ∈ filter p univ := n_ ⟨mem_univ x, h⟩
private lemma i_ {α β : Type*} [DecidableEq β] {f : α → β} {s : Finset α} {b : β}
 (h : b ∈ s.image f) : ∃ a ∈ s, f a = b := mem_image.mp h
private lemma b_ {b : Bool} (h : b = false) : ¬b = true := Bool.eq_false_iff.mp h
private lemma e_ {b : Bool} (h : ¬b = true) : b = false := Bool.eq_false_iff.mpr h
private lemma t_ {a b c : ℕ} (h : a < b) (k : b < c) : a < c := Nat.lt_trans h k
private lemma w_ {α : Type*} [Fintype α] (x : α) : x ∈ (univ : Finset α) := mem_univ x
private lemma a_ {a b c : ℝ} (h : a ≤ b) (k : 0 ≤ c) : c * a ≤ c * b :=
 mul_le_mul_of_nonneg_left h k
private lemma d_ {a b c : ℝ} (h : a ≤ b) (k : 0 ≤ c) : a * c ≤ b * c :=
 mul_le_mul_of_nonneg_right h k
private lemma o_ {a b : ℕ} (h : a < b) : a % b = a := Nat.mod_eq_of_lt h
private lemma l_ {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := mul_nonneg h k
private lemma y_ {r : ℝ} (h : 0 ≤ r) (k : r < 1) : ∑' m : ℕ, r ^ m = (1 - r)⁻¹ :=
 tsum_geometric_of_lt_one h k
private lemma v_ {a b c : ℕ} (h : a < b) (k : b ≤ c) : a < c := Nat.lt_of_lt_of_le h k
private lemma z_ (n : ℕ) (h : 2 ≤ n) : 0 < n - 1 := Nat.sub_pos_of_lt h
private lemma x_ {a : ℝ} (h : 0 ≤ a) (k : a ≤ 1) {m l : ℕ} (p : l ≤ m) :
 a ^ m ≤ a ^ l := pow_le_pow_of_le_one h k p
private abbrev A_ := @Or.inl
private abbrev B_ := @Or.inr
private abbrev E_ := @Classical.choose_spec
private abbrev O_ := @Classical.not_not
private noncomputable abbrev J_ := @Classical.dec
private lemma za : ((3 : Fin 4) : ℕ) = 3 := rfl
private lemma zb (x : ℕ) (h : x < 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
private lemma zc (v : ℕ) : (-1 : ℝ) ^ v * (-1 : ℝ) ^ v = 1 := by
 rw[← pow_add,← two_mul,pow_mul];norm_num
private noncomputable abbrev r_ := @Classical.choose
private noncomputable def qG {E : Type*} [Fintype E] [DecidableEq E] (P : E → E → ℝ) : ℕ → E → E → ℝ
 | 0, x, y => if x = y then 1 else 0
 | t + 1, x, y => ∑ z : E, qG P t x z * P z y
private noncomputable def xA {E : Type*} [Fintype E] (μ ν : E → ℝ) : ℝ :=
 (1 / 2 : ℝ) * ∑ x : E,|μ x - ν x|
private structure z5 {E : Type*} [Fintype E] (P : E → E → ℝ) (Z : E → ℝ) : Prop where
 P_nonneg : ∀ x y, 0 ≤ P x y
 P_sum : ∀ x, ∑ y : E, P x y = 1
 π_pos : ∀ x, 0 < Z x
 π_total : ∑ x : E, Z x = 1
 rev : ∀ x y, Z x * P x y = Z y * P y x
private lemma jJ {E : Type*} [Fintype E] [DecidableEq E] {P : E → E → ℝ}
 (hP : ∀ x y, 0 ≤ P x y) : ∀ t x y, 0 ≤ qG P t x y
 | 0, x, y => by
  simp only [qG];split_ifs <;> norm_num
 | t + 1, x, y =>
  sum_nonneg fun z _ => l_ (jJ hP t x z) (hP z y)
private lemma j3 {E : Type*} [Fintype E] [DecidableEq E] {P : E → E → ℝ}
 (Qq : ∀ x, ∑ y : E, P x y = 1) : ∀ t x, ∑ y : E, qG P t x y = 1
 | 0, x => by simp [qG]
 | t + 1, x => by
  simp only [qG];rw [sum_comm];simp_rw [← mul_sum, Qq, mul_one];exact j3 Qq t x
private lemma kM {E : Type*} [Fintype E] [DecidableEq E] (P : E → E → ℝ) (s : ℕ) :
 ∀ t x y, qG P (s + t) x y = ∑ z : E, qG P s x z * qG P t z y
 | 0, x, y => by simp [qG]
 | t + 1, x, y => by
  rw [← Nat.add_assoc];simp only [qG, kM P s t];simp_rw [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
private lemma k9 {E : Type*} [Fintype E] [DecidableEq E] {P Z} (hC : z5 (E := E) P Z) :
 ∀ t x y,Z x*qG P t x y=Z y*qG P t y x
 | 0,x,y=>by
  simp only[qG];by_cases h : x=y
  · subst h;simp
  · have h' : y≠x:=fun e=>h e.symm
    simp[h,h']
 | t+1,x,y=>by
  have Gw : qG P (t+1) y x = ∑ z : E,P y z*qG P t z x:=by
   rw[Nat.add_comm t 1,kM P 1 t y x];refine C_ fun z _=>?_
   simp[qG]
  rw[qG,Gw,mul_sum,mul_sum];refine C_ fun z _=>?_
  have h1:=k9 hC t x z;have h2:=hC.rev z y
  calc Z x * (qG P t x z * P z y)
      = (Z x*qG P t x z)*P z y:=by ring
    _ = qG P t z x * (Z z * P z y):=by rw[h1];ring
    _ = Z y * (P y z * qG P t z x):=by rw[h2];ring
private lemma ze {E : Type*} [Fintype E] [DecidableEq E] {P Z}
 (hC : z5 (E := E) P Z) (t : ℕ) (y : E) :
 ∑ x : E,Z x*qG P t x y=Z y:=by
 simp_rw [k9 hC t,← mul_sum,j3 hC.P_sum t y,mul_one]
private lemma zf {E : Type*} [Fintype E] (μ ν : E → ℝ) : 0 ≤ xA μ ν :=
 l_ (by norm_num) (sum_nonneg fun _ _ => N_ _)
private lemma zg {E : Type*} [Fintype E] {P Z} (hC : z5 (E := E) P Z) (μ : E → ℝ) :
 xA (fun y => ∑ x : E,μ x*P x y) Z ≤ xA μ Z:=by
 have A9 : ∀ y,Z y = ∑ x : E,Z x*P x y:=fun y=>by
  simp_rw [hC.rev,← mul_sum,hC.P_sum,mul_one]
 unfold xA;refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
 calc ∑ y : E,|(∑ x : E,μ x * P x y) - Z y|
     = ∑ y : E,|∑ x : E,(μ x-Z x)*P x y|:=by
         refine C_ fun y _=>?_
         rw[A9 y,← qd];exact c_ abs (C_ fun x _=>by ring)
   _ ≤ ∑ y : E,∑ x : E,|μ x - Z x| * P x y:=by
         refine L_ fun y _=>?_
         refine (qr _ _).trans (L_ fun x _=>?_)
         rw[abs_mul,abs_of_nonneg (hC.P_nonneg x y)]
   _ = ∑ x : E,|μ x - Z x| * ∑ y : E,P x y:=by
         rw[sum_comm];simp_rw [← mul_sum]
   _ = ∑ x : E,|μ x - Z x| := by simp_rw [hC.P_sum,mul_one]
private lemma zh {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
 {P : E → E → ℝ} (hP : ∀ x y, 0 ≤ P x y) (Ab : ∀ x, 0 < P x x)
 (Ba : ∀ x y, ∃ t : ℕ, 0 < qG P t x y) :
 ∃ T : ℕ, 1 ≤ T ∧ ∀ x y : E, 0 < qG P T x y := by
 have Xu : ∀ {s t x y},s ≤ t → 0 < qG P s x y → 0 < qG P t x y:=by
  intro s t x y A9 y0;obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le A9;induction k with
  | zero=>simpa using y0
  | succ k ih =>
   rw[← Nat.add_assoc,qG];exact sum_pos' (fun z _=>l_ (jJ hP _ x z) (hP z y))
    ⟨y,w_ y,mul_pos (ih (Nat.le_add_right s k)) (Ab y)⟩
 choose tf D4 using fun p : E × E=>Ba p.1 p.2
 refine ⟨1+univ.sup tf,by omega,fun x y=>?_⟩
 have U5 : tf (x,y)≤1+univ.sup tf:=(le_sup (f:=tf) (w_ (x,y))).trans (by omega)
 exact Xu U5 (D4 (x,y))
private lemma zi {E : Type*} [Fintype E]
 {Q : E → E → ℝ} {Z : E → ℝ} {J : ℝ}
 (Ct : ∀ x, ∑ y : E, Q x y = 1)
 (Bj : ∀ y, ∑ x : E, Z x * Q x y = Z y)
 (hπsum : ∑ x : E, Z x = 1)
 (_ : 0 ≤ J) (_ : J ≤ 1)
 (J3 : ∀ x y, J * Z y ≤ Q x y)
 (μ : E → ℝ) (hμsum : ∑ x : E, μ x = 1) :
 xA (fun y => ∑ x : E, μ x * Q x y) Z ≤ (1 - J) * xA μ Z := by
 let R : E → E → ℝ:=fun x y=>Q x y - J*Z y
 have VD : ∀ x y,0 ≤ R x y:=fun x y=>sub_nonneg.mpr (J3 x y)
 have KD : ∀ x,∑ y : E,R x y=1 - J:=fun x=>by
  simp only[R,qd,Ct x,← mul_sum,hπsum,mul_one]
 have yw : ∀ y,(∑ x : E,μ x*Q x y)-Z y = ∑ x : E,(μ x-Z x)*R x y:=fun y=>by
  have h1 : ∑ x : E,(μ x-Z x)*(J*Z y)=0:=by
   rw[← sum_mul,qd,hμsum,hπsum,sub_self,zero_mul]
  calc (∑ x : E,μ x * Q x y) - Z y
      = ∑ x : E,(μ x-Z x)*Q x y:=by
          rw[← Bj y,← qd];congr 1;ext x;ring
    _ = (∑ x : E,(μ x - Z x) * Q x y) - ∑ x : E,(μ x - Z x) * (J * Z y):=by
          rw[h1,sub_zero]
    _ = ∑ x : E,(μ x - Z x) * R x y:=by
          rw[← qd];congr 1;ext x;simp only[R];ring
 unfold xA;rw[← mul_assoc,mul_comm (1-J),mul_assoc]
 refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
 calc ∑ y : E,|(∑ x : E,μ x * Q x y) - Z y|
     = ∑ y : E,|∑ x : E,(μ x-Z x)*R x y|:=by simp_rw [yw]
   _ ≤ ∑ y : E,∑ x : E,|μ x - Z x| * R x y:=by
         refine L_ fun y _=>(qr _ _).trans (L_ fun x _=>?_)
         rw[abs_mul,abs_of_nonneg (VD x y)]
   _ = ∑ x : E,|μ x - Z x| * ∑ y : E,R x y:=by
         rw[sum_comm];simp_rw [← mul_sum]
   _ = (1 - J) * ∑ x : E,|μ x - Z x| := by
         simp_rw [KD,mul_comm _ (1-J),← mul_sum]
private lemma zj {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
 {P : E → E → ℝ} {Z : E → ℝ} (hC : z5 P Z)
 (Ab : ∀ x, 0 < P x x)
 (Ba : ∀ x y, ∃ t : ℕ, 0 < qG P t x y) (WW : E) :
 Tendsto (fun t : ℕ => xA (qG P t WW) Z) atTop (nhds 0) := by
 obtain ⟨T,hT1,Cg⟩:=zh hC.P_nonneg Ab Ba;have Fl : 0 < T:=by omega
 let YG : E × E → ℝ:=fun p=>qG P T p.1 p.2/Z p.2
 obtain ⟨pmin,_,C8⟩:=exists_min_image (univ : Finset (E × E)) YG univ_nonempty
 let J:ℝ:=min 1 (YG pmin)
 have hδpos : 0 < J:=lt_min zero_lt_one (div_pos (Cg pmin.1 pmin.2) (hC.π_pos pmin.2))
 have hδ1 : J≤1:=min_le_left _ _
 have J3 : ∀ x y,J*Z y ≤ qG P T x y:=fun x y=>by
  have U5 : J ≤ qG P T x y/Z y:=(min_le_right _ _).trans (C8 (x,y) (w_ _))
  exact (le_div_iff₀ (hC.π_pos y)).mp U5
 have Kr : ∀ k:ℕ,xA (qG P (k*T) WW) Z≤(1-J) ^ k*xA (qG P 0 WW) Z:=by
  intro k;induction k with
  | zero=>simp
  | succ k ih =>
   have wz : qG P ((k+1)*T) WW =
    fun y => ∑ z : E,qG P (k*T) WW z*qG P T z y:=by
    ext y;rw[Nat.succ_mul,kM]
   rw[wz,pow_succ',mul_assoc];exact (zi (j3 hC.P_sum T) (ze hC T) hC.π_total
    hδpos.le hδ1 J3 _ (j3 hC.P_sum (k*T) WW)).trans
    (a_ ih (sub_nonneg.mpr hδ1))
 have Xu : ∀ s r:ℕ,xA (qG P (s+r) WW) Z ≤ xA (qG P s WW) Z:=by
  intro s r;induction r with
  | zero=>simp
  | succ r ih =>
   rw[← Nat.add_assoc];exact (zg hC (qG P (s+r) WW)).trans ih
 have Jl : ∀ t:ℕ,xA (qG P t WW) Z≤(1-J)^(t/T)*xA (qG P 0 WW) Z:=fun t=>by
  have VP : t/T*T+t % T=t:=by rw[Nat.mul_comm];exact h_ t T
  calc xA (qG P t WW) Z
      = xA (qG P (t/T*T+t % T) WW) Z:=by rw[VP]
    _ ≤ xA (qG P (t / T * T) WW) Z:=Xu _ _
    _ ≤ (1 - J) ^ (t / T) * xA (qG P 0 WW) Z:=Kr (t / T)
 have Jp : Tendsto (fun k:ℕ => (1-J) ^ k) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
 have ZM : Tendsto (fun t:ℕ => t/T) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b=>Filter.eventually_atTop.mpr
   ⟨b*T,fun t ht=>(Nat.le_div_iff_mul_le Fl).mpr ht⟩
 have VZ : Tendsto
  (fun t:ℕ => (1-J)^(t/T)*xA (qG P 0 WW) Z) atTop (nhds 0):=by
  simpa using (Jp.comp ZM).mul_const (xA (qG P 0 WW) Z)
 exact squeeze_zero (fun t=>zf _ _) Jl VZ
private lemma zk {E : Type*} [Fintype E] [DecidableEq E]
 {P : E → E → ℝ} {Z : E → ℝ} (hC : z5 P Z) (S : Finset E) :
 ∀ t : ℕ, ∑ x ∈ S, ∑ y ∈ Sᶜ, Z x * qG P t x y ≤ (t : ℝ) * ∑ x ∈ S, ∑ y ∈ Sᶜ, Z x * P x y
 | 0 => by
  simp only [qG, cast_zero, zero_mul];refine sum_nonpos fun x hx => sum_nonpos fun y hy => ?_
  have Ys : x ≠ y := fun e => (mem_compl.mp hy) (e ▸ hx)
  simp[Ys]
 | t+1=>by
  let Q1:ℝ:=∑ x ∈ S,∑ y ∈ Sᶜ,Z x*P x y
  have yF : ∑ x ∈ S,∑ y ∈ Sᶜ,Z x*qG P (t+1) x y =
   (∑ x ∈ S,∑ y ∈ Sᶜ,∑ z ∈ S,Z x*(qG P t x z*P z y)) +
   (∑ x ∈ S,∑ y ∈ Sᶜ,∑ z ∈ Sᶜ,Z x*(qG P t x z*P z y)):=by
   rw[← qc];refine C_ fun x _=>?_
   rw[← qc];refine C_ fun y _=>?_
   rw[qG,mul_sum,← sum_add_sum_compl S]
  have ZK : ∑ x ∈ S,∑ y ∈ Sᶜ,∑ z ∈ S,Z x*(qG P t x z*P z y) ≤ Q1:=by
   calc ∑ x ∈ S,∑ y ∈ Sᶜ,∑ z ∈ S,Z x * (qG P t x z * P z y)
       = ∑ z ∈ S,∑ y ∈ Sᶜ,(∑ x ∈ S,Z x*qG P t x z)*P z y:=by
           rw[sum_comm]
           conv_lhs=>arg 2;ext y;rw[sum_comm]
           rw[sum_comm];refine C_ fun z _=>C_ fun y _=>?_
           rw[sum_mul];exact C_ fun x _=>(mul_assoc _ _ _).symm
     _ ≤ ∑ z ∈ S,∑ y ∈ Sᶜ,Z z * P z y:=by
           refine L_ fun z _=>L_ fun y _=>?_
           refine mul_le_mul_of_nonneg_right ?_ (hC.P_nonneg z y)
           calc ∑ x ∈ S,Z x * qG P t x z
               ≤ ∑ x : E,Z x*qG P t x z:=sum_le_univ_sum_of_nonneg fun x =>
                   l_ (hC.π_pos x).le (jJ hC.P_nonneg t x z)
             _ = Z z:=ze hC t z
  have ZL : ∑ x ∈ S,∑ y ∈ Sᶜ,∑ z ∈ Sᶜ,Z x*(qG P t x z*P z y) ≤
   ∑ x ∈ S,∑ z ∈ Sᶜ,Z x*qG P t x z:=by
   refine L_ fun x _=>?_
   rw[sum_comm];refine L_ fun z _=>?_
   simp_rw [← mul_assoc,← mul_sum];refine mul_le_of_le_one_right
    (l_ (hC.π_pos x).le (jJ hC.P_nonneg t x z)) ?_
   calc ∑ y ∈ Sᶜ,P z y ≤ ∑ y : E,P z y :=
         sum_le_univ_sum_of_nonneg fun y=>hC.P_nonneg z y
     _ = 1:=hC.P_sum z
  have B4:=zk hC S t;rw[yF,Nat.cast_add,Nat.cast_one];linarith
private lemma zl {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
 {P : E → E → ℝ} {Z : E → ℝ} (hC : z5 P Z)
 (ET : ∀ x : E, Tendsto (fun t => xA (qG P t x) Z) atTop (nhds 0))
 (S : Finset E) (QJ : 0 < ∑ x ∈ S, Z x) (Ap : ∑ x ∈ S, Z x ≤ 1 / 2)
 {φ ε : ℝ} (hφ : 0 < φ) (hε0 : 0 < ε) (_ : ε < 1 / 2)
 (CN : ∑ x ∈ S, ∑ y : E, (if y ∈ S then 0 else Z x * P x y) ≤ φ * ∑ x ∈ S, Z x) :
 (1 / 2 - ε) / φ ≤ ((sInf {t : ℕ | ∀ x : E, xA (qG P t x) Z ≤ ε} : ℕ) : ℝ) := by
 have Jq : S.Nonempty:=nonempty_iff_ne_empty.mpr fun he=>by
  rw[he,sum_empty] at QJ;linarith
 have Z6 : {t:ℕ | ∀ x : E,xA (qG P t x) Z ≤ ε}.Nonempty:=by
  have Ut : ∀ x : E,∀ᶠ t:ℕ in atTop,xA (qG P t x) Z ≤ ε:=fun x =>
   ((ET x).eventually (ge_mem_nhds hε0))
  choose tf D4 using fun x : E=>Filter.eventually_atTop.mp (Ut x)
  exact ⟨univ.sup tf,fun x=>D4 x _ (le_sup (f:=tf) (w_ x))⟩
 let WQ:ℕ:=sInf {t:ℕ | ∀ x : E,xA (qG P t x) Z ≤ ε}
 have ht₀ : ∀ x : E,xA (qG P WQ x) Z ≤ ε:=Nat.sInf_mem Z6
 have JX : ∑ x ∈ S,∑ y ∈ Sᶜ,Z x*P x y ≤ φ * ∑ x ∈ S,Z x:=by
  refine (H_ (C_ fun x _=>?_)).trans CN
  rw[← sum_subset (subset_univ Sᶜ) fun y _ hy=>if_pos (Finset.notMem_compl.mp hy)]
  exact C_ fun y hy=>(if_neg (mem_compl.mp hy)).symm
 have En : ∑ x ∈ S,Z x*(∑ y ∈ Sᶜ,qG P WQ x y)≤((WQ:ℝ) * φ) * ∑ x ∈ S,Z x:=by
  have h1 : ∑ x ∈ S,Z x*(∑ y ∈ Sᶜ,qG P WQ x y) = ∑ x ∈ S,∑ y ∈ Sᶜ,Z x*qG P WQ x y :=
   C_ fun _ _=>mul_sum _ _ _
  rw[h1];exact (zk hC S WQ).trans (by
   calc (WQ : ℝ) * ∑ x ∈ S,∑ y ∈ Sᶜ,Z x * P x y
       ≤ (WQ:ℝ)*(φ * ∑ x ∈ S,Z x):=a_ JX (cast_nonneg WQ)
     _ = (WQ : ℝ) * φ * ∑ x ∈ S,Z x:=(mul_assoc _ _ _).symm)
 have UH : ∃ x ∈ S,∑ y ∈ Sᶜ,qG P WQ x y≤(WQ:ℝ) * φ:=by
  by_contra UT
  have AJ : ((WQ:ℝ) * φ) * ∑ x ∈ S,Z x < ∑ x ∈ S,Z x*(∑ y ∈ Sᶜ,qG P WQ x y):=by
   rw[mul_sum];refine Finset.sum_lt_sum_of_nonempty Jq fun x hx=>?_
   have VX : (WQ:ℝ) * φ < ∑ y ∈ Sᶜ,qG P WQ x y:=lt_of_not_ge fun U5=>UT ⟨x,hx,U5⟩
   have:=mul_lt_mul_of_pos_left VX (hC.π_pos x)
   linarith
  linarith
 obtain ⟨WX,_,hx₁⟩:=UH;have EZ : 1/2 - ∑ y ∈ Sᶜ,qG P WQ WX y ≤ xA (qG P WQ WX) Z:=by
  have Qf : ∑ y ∈ S,(qG P WQ WX y-Z y) ≤ ∑ y ∈ S,|qG P WQ WX y-Z y| :=
   L_ fun y _=>le_abs_self _
  have Ka : ∑ y ∈ Sᶜ,(Z y-qG P WQ WX y) ≤ ∑ y ∈ Sᶜ,|qG P WQ WX y-Z y| :=
   L_ fun y _=>by rw[abs_sub_comm];exact le_abs_self _
  have FM : ∑ y ∈ S,qG P WQ WX y + ∑ y ∈ Sᶜ,qG P WQ WX y=1:=by
   rw[sum_add_sum_compl];exact j3 hC.P_sum WQ WX
  have hπS : ∑ y ∈ S,Z y + ∑ y ∈ Sᶜ,Z y=1:=by
   rw[sum_add_sum_compl];exact hC.π_total
  have HK : ∑ y : E,|qG P WQ WX y-Z y| =
   ∑ y ∈ S,|qG P WQ WX y-Z y| + ∑ y ∈ Sᶜ,|qG P WQ WX y-Z y| :=
   (sum_add_sum_compl S _).symm
  simp only[qd] at Qf Ka;unfold xA;linarith
 have hε_lb : 1/2 - (WQ:ℝ) * φ ≤ ε:=by linarith [ht₀ WX]
 rw[div_le_iff₀ hφ];linarith
private def qB (n : ℕ) : Type :=
 {p : Fin (n + 1) × Fin (n + 1) × Fin 4 //
  ¬(p.1.1 = n ∧ p.2.2.1 = 0) ∧ ¬(p.2.1.1 = n ∧ p.2.2.1 = 1) ∧
  ¬(p.1.1 = 0 ∧ p.2.2.1 = 2) ∧ ¬(p.2.1.1 = 0 ∧ p.2.2.1 = 3)}
private instance (n : ℕ) : Fintype (qB n) := Subtype.fintype _
private instance (n : ℕ) : DecidableEq (qB n) := Subtype.instDecidableEq
private def zJ (u : ℕ) (d : Fin 4) : ℕ :=
 if d.1 = 0 then 3 * u + 1 else if d.1 = 2 then 3 * u - 1 else 3 * u
private def zK (v : ℕ) (d : Fin 4) : ℕ :=
 if d.1 = 1 then 3 * v + 1 else if d.1 = 3 then 3 * v - 1 else 3 * v
private def qA {n : ℕ} (c : qB n) : V_ n := ⟨(⟨zJ c.1.1.1 c.1.2.2,by
 rcases c with ⟨⟨u,v,d⟩,h0,_,h2,_⟩;dsimp only at h0 h2 ⊢;simp only[zJ];split_ifs<;>omega⟩,
 ⟨zK c.1.2.1 c.1.2.2,by
  rcases c with ⟨⟨u,v,d⟩,_,h1,_,h3⟩;dsimp only at h1 h3 ⊢;simp only[zK];split_ifs<;>omega⟩),
 by
  rcases c with ⟨⟨u,v,d⟩,h0,h1,h2,h3⟩;dsimp only at h0 h1 h2 h3 ⊢
  have hd : d.1=0∨d.1=1∨d.1=2∨d.1=3:=by omega
  have:=u.2;have:=v.2
  rcases hd with hd|hd|hd|hd <;>
   simp only[IsSqOctCoord,zJ,zK,hd,↓reduceIte]<;>norm_num<;>omega⟩
private def x9 {n : ℕ} (w : V_ n) : qB n :=
 let x:=w.1.1.1;let y:=w.1.2.1;let d : Fin 4 :=
  if x % 3 = 1 then ⟨0,by omega⟩
  else if y % 3 = 1 then ⟨1,by omega⟩
  else if x % 3 = 2 then ⟨2,by omega⟩
  else ⟨3,by omega⟩
 ⟨(⟨(x + 1) / 3,by have:=w.1.1.2;have:=w.2;simp only[IsSqOctCoord] at this;omega⟩,
   ⟨(y + 1) / 3,by have:=w.1.2.2;have:=w.2;simp only[IsSqOctCoord] at this;omega⟩, d),
  by
   have hx:=w.1.1.2;have hy:=w.1.2.2;have hw:=w.2;simp only[IsSqOctCoord] at hw
   dsimp only[x,y,d];split_ifs <;> norm_num <;> omega⟩
private def q9 (n : ℕ) : qB n ≃ V_ n where
 toFun := qA
 invFun:=x9
 left_inv c:=by
  have hL : ∀ u v d:ℕ,d<4 → ¬(u=0∧d=2) → ¬(v=0∧d=3) →
   let x:=if d=0 then 3*u+1 else if d=2 then 3*u-1 else 3*u
   let y:=if d=1 then 3*v+1 else if d=3 then 3*v-1 else 3*v
   (x+1)/3=u∧(y+1)/3=v ∧
   (if x % 3=1 then 0 else if y % 3=1 then 1 else if x % 3=2 then 2 else 3)=d:=by
   intro u v d hd h2 h3;rcases (zb d (by omega)) with rfl|rfl|rfl|rfl<;>dsimp only
   · rw[if_pos rfl,if_neg (by omega),if_neg (by omega),
         if_pos (by omega : (3*u+1) % 3=1)];omega
   · rw[if_neg (by omega),if_neg (by omega),if_pos rfl,
         if_neg (by omega : ¬(3*u) % 3=1),if_pos (by omega : (3*v+1) % 3=1)];omega
   · rw[if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega),
         if_neg (by omega : ¬(3*u-1) % 3=1),if_neg (by omega : ¬(3*v) % 3=1),
         if_pos (by omega : (3*u-1) % 3=2)];omega
   · rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl,
         if_neg (by omega : ¬(3*u) % 3=1),if_neg (by omega : ¬(3*v-1) % 3=1),
         if_neg (by omega : ¬(3*u) % 3=2)];omega
  have h:=hL c.1.1.1 c.1.2.1.1 c.1.2.2.1 c.1.2.2.2 c.2.2.2.1 c.2.2.2.2
  have hd : ∀ w : V_ n,(x9 w).1.2.2.1=(if w.1.1.1 % 3=1 then 0
   else if w.1.2.1 % 3=1 then 1 else if w.1.1.1 % 3=2 then 2 else 3):=fun w=>by
   dsimp only[x9];split_ifs<;>rfl
  exact s_ (p_ (f_ h.1)
   (p_ (f_ h.2.1) (f_ ((hd (qA c)).trans h.2.2))))
 right_inv w:=by
  have hR : ∀ x y d:ℕ,IsSqOctCoord (x,y) →
   d=(if x % 3=1 then 0 else if y % 3=1 then 1 else if x % 3=2 then 2 else 3) →
   (if d=0 then 3*((x+1)/3)+1
    else if d=2 then 3*((x+1)/3)-1 else 3*((x+1)/3))=x ∧
   (if d=1 then 3*((y+1)/3)+1
    else if d=3 then 3*((y+1)/3)-1 else 3*((y+1)/3))=y:=by
   rintro x y d (⟨c1,c2⟩ | ⟨c1,c2⟩) hd<;>dsimp only at c1 c2
   · by_cases b : y % 3=1
     · rw[show d=1 by rw[hd,if_neg (by omega),if_pos b]];norm_num;omega
     · rw[show d=3 by rw[hd,if_neg (by omega),if_neg b,if_neg (by omega)]]
       norm_num;omega
   · by_cases a : x % 3=1
     · rw[show d=0 by rw[hd,if_pos a]];norm_num;omega
     · rw[show d=2 by rw[hd,if_neg a,if_neg (by omega),if_pos (by omega)]]
       norm_num;omega
  have h:=hR w.1.1.1 w.1.2.1 _ w.2 rfl;have hd : (x9 w).1.2.2.1=(if w.1.1.1 % 3=1 then 0
   else if w.1.2.1 % 3=1 then 1 else if w.1.1.1 % 3=2 then 2 else 3):=by
   dsimp only[x9];split_ifs<;>rfl
  exact s_ (p_
   (f_ (by change zJ ((w.1.1.1+1)/3) _=_;dsimp only[zJ];rw[hd];exact h.1))
   (f_ (by change zK ((w.1.2.1+1)/3) _=_;dsimp only[zK];rw[hd];exact h.2)))
private lemma zm (n : ℕ) :
 Fintype.card (V_ n) = 4 * n * (n + 1) := by
 rw[← Fintype.card_congr (q9 n)];have Qq : Fintype.card (qB n) =
  ∑ u : Fin (n+1),∑ v : Fin (n+1),
   (u_ fun d : Fin 4 => ¬(u.1=n∧d.1=0) ∧ ¬(v.1=n∧d.1=1) ∧
    ¬(u.1=0∧d.1=2) ∧ ¬(v.1=0∧d.1=3)).card:=by
  refine (Fintype.card_subtype _).trans ?_
  have : ∀ (P : Fin (n+1) × Fin (n+1) × Fin 4 → Prop) [DecidablePred P],
   (u_ fun p=>P p).card =
    ∑ u : Fin (n+1),∑ v : Fin (n+1),(u_ fun d=>P (u,v,d)).card:=by
   intro P _;simp_rw [card_filter];rw[sum_prod_type];exact C_ fun _ _=>sum_prod_type _
  exact this _
 rw[Qq];have h4 : ∀ (u v : Fin (n+1)),
  (u_ fun d : Fin 4 => ¬(u.1=n∧d.1=0) ∧ ¬(v.1=n∧d.1=1) ∧
   ¬(u.1=0∧d.1=2) ∧ ¬(v.1=0∧d.1=3)).card =
  (if u.1=n then 0 else 1)+(if v.1=n then 0 else 1) +
  (if u.1=0 then 0 else 1)+(if v.1=0 then 0 else 1):=fun u v=>by
  rw[card_filter,Fin.sum_univ_four];simp only[val_zero,val_one,val_two,za];norm_num
 simp_rw [h4,qc];have yf : ∀ k : Fin (n+1),
  ∑ x : Fin (n+1),(if x.1=k.1 then (0:ℕ) else 1)=n:=fun k=>by
  have h1 : ∑ x : Fin (n+1),(if x.1=k.1 then (0:ℕ) else 1)=(univ.erase k).card:=by
   rw[sum_ite,sum_const_zero,zero_add,sum_const,qb,mul_one];congr 1;ext x
   simp only[mem_filter,mem_univ,true_and,mem_erase,ne_eq, and_true,ext_iff]
  rw[h1,card_erase_of_mem (w_ k),card_univ,qo];omega
 have J7 : ∑ x : Fin (n+1),(if x.1=n then (0:ℕ) else 1)=n:=yf ⟨n,lt_succ_self n⟩
 have J8 : ∑ x : Fin (n+1),(if x.1=0 then (0:ℕ) else 1)=n:=yf ⟨0,Nat.zero_lt_succ n⟩
 simp only[sum_const,card_univ,qo,qb];simp_rw [← mul_sum,J7,J8];ring
private lemma k4 (n : ℕ) :
 Fintype.card (F_ n) = n ^ 2 + (n - 1) ^ 2 := by
 simp[F_,sq]
private lemma zn {n : ℕ} {u v : V_ n} (h : GridAdj n u v) : GridAdj n v u := (G_ n).adj_symm h
private abbrev qI {n : ℕ} (a b : qB n) : Prop := (a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧
 ((a.1.2.2.1+1) % 4=b.1.2.2.1∨(b.1.2.2.1+1) % 4=a.1.2.2.1)) ∨
 (a.1.2.1=b.1.2.1∧((a.1.2.2.1=0∧b.1.2.2.1=2∧b.1.1.1=a.1.1.1+1) ∨
  (b.1.2.2.1=0∧a.1.2.2.1=2∧a.1.1.1=b.1.1.1+1))) ∨
 (a.1.1=b.1.1∧((a.1.2.2.1=1∧b.1.2.2.1=3∧b.1.2.1.1=a.1.2.1.1+1) ∨
  (b.1.2.2.1=1∧a.1.2.2.1=3∧a.1.2.1.1=b.1.2.1.1+1)))
private lemma xP {n : ℕ} (a b : qB n) :
 GridAdj n (qA a) (qA b) ↔ qI a b := by
 have Ys : qA a≠qA b ↔ a≠b:=(q9 n).injective.ne_iff
 have Gq : (qA a).1.1.1=zJ a.1.1.1 a.1.2.2:=rfl
 have Gb : (qA a).1.2.1=zK a.1.2.1.1 a.1.2.2:=rfl
 have Yz : (qA b).1.1.1=zJ b.1.1.1 b.1.2.2:=rfl
 have UD : (qA b).1.2.1=zK b.1.2.1.1 b.1.2.2:=rfl
 simp only[GridAdj,Ys,Gq,Gb,Yz,UD,qI,max_le_iff,zJ,zK]
 have Us : a≠b ↔ ¬(a.1.1.1=b.1.1.1∧a.1.2.1.1=b.1.2.1.1∧a.1.2.2.1=b.1.2.2.1) :=
  not_congr ⟨fun e=>e▸⟨rfl,rfl,rfl⟩, fun ⟨e1,e2,e3⟩ => s_ (p_ (f_ e1) (p_ (f_ e2) (f_ e3)))⟩
 rw[Us];simp only[ext_iff];rcases a with ⟨⟨⟨u1,FL⟩,⟨v1,UY⟩,⟨d1,UE⟩⟩,a0,a1,a2,a3⟩
 rcases b with ⟨⟨⟨u2,FT⟩,⟨v2,Uq⟩,⟨d2,UR⟩⟩,b0,b1,b2,b3⟩;dsimp only at *
 rcases (zb d1 (by omega)) with rfl|rfl|rfl|rfl <;>
   rcases (zb d2 (by omega)) with rfl|rfl|rfl|rfl <;>
   (norm_num at a2 a3 b2 b3 ⊢;omega)
private def zY {n : ℕ} (i j : ℕ) (c : qB n) : Prop :=
 (c.1.1.1 = i ∧ c.1.2.1 = j ∧ (c.1.2.2.1 = 0 ∨ c.1.2.2.1 = 1)) ∨
 (c.1.1.1 = i + 1 ∧ c.1.2.1 = j ∧ (c.1.2.2.1 = 1 ∨ c.1.2.2.1 = 2)) ∨
 (c.1.1.1 = i + 1 ∧ c.1.2.1 = j + 1 ∧ (c.1.2.2.1 = 2 ∨ c.1.2.2.1 = 3)) ∨
 (c.1.1.1 = i ∧ c.1.2.1 = j + 1 ∧ (c.1.2.2.1 = 3 ∨ c.1.2.2.1 = 0))
private lemma zo {n i j : ℕ} (hi : i < n) (hj : j < n) (a : qB n) (hu : zY i j a) :
 ∃ Vl Vm : qB n, Vl ≠ Vm ∧ ∀ b : qB n, (zY i j b ∧ qI a b) ↔ (b = Vl ∨ b = Vm) := by
 have C3:=a.1.1.2;have hva:=a.1.2.1.2;have Bd:=a.1.2.2.2;rcases a.2 with ⟨_,_,_,_⟩
 set ua:=a.1.1.1;set va:=a.1.2.1.1;set da:=a.1.2.2.1;let mk : ∀ (p q r:ℕ),p ≤ n → q ≤ n → r<4 →
  ¬(p=n∧r=0) ∧ ¬(q=n∧r=1) ∧ ¬(p=0∧r=2) ∧ ¬(q=0∧r=3) →
  qB n:=fun p q r hp hq hr Cs=>⟨(⟨p,by omega⟩,⟨q,by omega⟩,⟨r,hr⟩),Cs⟩
 have hk : ∀ (u0 v0 d0 p1 b1 r1 p2 b2 r2:ℕ),ua=u0 → va=v0 → da=d0 →
  (p1 ≤ n∧b1 ≤ n∧r1<4 ∧
   (¬(p1=n∧r1=0) ∧ ¬(b1=n∧r1=1) ∧ ¬(p1=0∧r1=2) ∧ ¬(b1=0∧r1=3)) ∧
   p2 ≤ n∧b2 ≤ n∧r2<4 ∧
   (¬(p2=n∧r2=0) ∧ ¬(b2=n∧r2=1) ∧ ¬(p2=0∧r2=2) ∧ ¬(b2=0∧r2=3)) ∧
   r1≠r2) →
  (∀ ub vb db,
   ((((ub=i∧vb=j∧(db=0∨db=1))∨(ub=i+1∧vb=j∧(db=1∨db=2)) ∨
    (ub=i+1∧vb=j+1∧(db=2∨db=3)) ∨
    (ub=i∧vb=j+1∧(db=3∨db=0))) ∧
    ((u0=ub∧v0=vb∧((d0+1) % 4=db∨(d0+3) % 4=db)) ∨
     (v0=vb∧((d0=0∧db=2∧ub=u0+1)∨(db=0∧d0=2∧u0=ub+1))) ∨
     (u0=ub∧((d0=1∧db=3∧vb=v0+1)∨(db=1∧d0=3∧v0=vb+1))))) ↔
    ((ub=p1∧vb=b1∧db=r1)∨(ub=p2∧vb=b2∧db=r2)))) →
  ∃ Vl Vm : qB n,Vl≠Vm ∧ ∀ b : qB n, (zY i j b∧qI a b) ↔ (b=Vl∨b=Vm):=by
  rintro _ _ _ WI WM WO WK WN WP rfl rfl rfl ⟨AY,Ge,DI,Dl,CG,FN,FX,Di,Dv⟩ yE
  refine ⟨mk WI WM WO AY Ge DI Dl,mk WK WN WP CG FN FX Di,
   fun e=>Dv (c_ (fun c : qB n=>c.1.2.2.1) e),fun b=>?_⟩
  rcases b with ⟨⟨⟨ub,_⟩,⟨vb,_⟩,⟨db,C0⟩⟩,_⟩;dsimp only[qB] at *;dsimp only[zY,qI,mk]
  simp only[Subtype.mk.injEq,Prod.mk.injEq,ext_iff]
  rw[show ((db+1) % 4=da)=((da+3) % 4=db) from propext (by omega)];exact yE ub vb db
 change (ua=i∧va=j∧(da=0∨da=1))∨(ua=i+1∧va=j∧(da=1∨da=2)) ∨
  (ua=i+1∧va=j+1∧(da=2∨da=3)) ∨
  (ua=i∧va=j+1∧(da=3∨da=0)) at hu
 clear mk;rcases hu with
  ⟨e1,e2,e3 | e3⟩ | ⟨e1,e2,e3 | e3⟩ | ⟨e1,e2,e3 | e3⟩ | ⟨e1,e2,e3 | e3⟩
 · exact hk i j 0 i j 1 (i+1) j 2 e1 e2 e3 (by omega) fun _ _ _=>by norm_num;omega
 · exact hk i j 1 i j 0 i (j+1) 3 e1 e2 e3 (by omega) fun _ _ _=>by norm_num;omega
 · exact hk (i+1) j 1 (i+1) j 2 (i+1) (j+1) 3 e1 e2 e3 (by omega) fun _ _ _=>by
     norm_num;omega
 · exact hk (i+1) j 2 i j 0 (i+1) j 1 e1 e2 e3 (by omega) fun _ _ _=>by norm_num;omega
 · exact hk (i+1) (j+1) 2 (i+1) (j+1) 3 i (j+1) 0 e1 e2 e3 (by omega)
     fun _ _ _=>by norm_num;omega
 · exact hk (i+1) (j+1) 3 (i+1) j 1 (i+1) (j+1) 2 e1 e2 e3 (by omega)
     fun _ _ _=>by norm_num;omega
 · exact hk i (j+1) 3 i j 1 i (j+1) 0 e1 e2 e3 (by omega) fun _ _ _=>by norm_num;omega
 · exact hk i (j+1) 0 i (j+1) 3 (i+1) (j+1) 2 e1 e2 e3 (by omega) fun _ _ _=>by
     norm_num;omega
private lemma zp {n : ℕ} (hn : 1 ≤ n) (f : F_ n)
 {u : V_ n} (hu : u ∈ W_ n f) :
 ((W_ n f).filter fun v => (G_ n).Adj u v).card = 2 := by
 let a : qB n:=x9 u
 have C3 : u=qA a:=((q9 n).right_inv u).symm
 have ZZ : ((W_ n f).filter fun v=>(G_ n).Adj u v).card=(u_ fun b : qB n =>
  qA b ∈ W_ n f∧qI a b).card:=by
  refine Finset.card_bij (fun v _=>x9 v)
   (fun v hv=>?_) (fun WT _ WU _ h=>(q9 n).symm.injective h)
   (fun b hb=>?_)
  · rcases m_ hv with ⟨DD,wp⟩
    have F0 : qA (x9 v)=v:=(q9 n).right_inv v
    exact n_ ⟨w_ _,F0.symm▸DD, (xP a _).mp (by rwa [← C3,F0])⟩
  · rcases m_ hb with ⟨_,Fp,wp⟩
    exact ⟨qA b,n_
      ⟨Fp,C3▸(xP a b).mpr wp⟩,(q9 n).left_inv b⟩
 rw[ZZ];rw[C3] at hu;clear ZZ C3;cases f with
 | inl ij =>
  have KG : ∀ c : qB n, qA c ∈ W_ n (inl ij) ↔ zY ij.1.1 ij.2.1 c:=by
   rintro ⟨⟨⟨uc,_⟩,⟨vc,_⟩,⟨dc,E8⟩⟩,_,_,Aw,hc3⟩;dsimp only at Aw hc3
   dsimp only[W_,faceVertices];simp only[xx];dsimp only[qA,zJ,zK,zY]
   rcases (zb dc (by omega)) with rfl|rfl|rfl|rfl <;>
     (norm_num at Aw hc3 ⊢;omega)
  rw[KG] at hu;obtain ⟨Vl,Vm,Ys,yE⟩:=zo ij.1.2 ij.2.2 a hu;have Yu : (u_ fun b : qB n =>
   qA b ∈ W_ n (inl ij)∧qI a b) = {Vl,Vm}:=by
   ext b;simp only[xx,mem_insert, qp,KG,yE]
  rw[Yu,card_pair Ys]
 | inr ij =>
  have U3 : ∀ c : qB n, qA c ∈ W_ n (inr ij) ↔ c.1.1.1=ij.1.1+1∧c.1.2.1=ij.2.1+1:=by
   rintro ⟨⟨⟨uc,_⟩,⟨vc,_⟩,⟨dc,E8⟩⟩,_⟩;dsimp only[W_,faceVertices,qA,zJ,zK];simp only[xx]
   rcases (zb dc (by omega)) with rfl|rfl|rfl|rfl <;>
     (norm_num;omega)
  simp_rw [U3] at hu ⊢;clear U3
  have:=ij.1.2;have:=ij.2.2;have ha4:=a.1.2.2.2
  let Vl : qB n:=⟨(a.1.1,a.1.2.1,⟨(a.1.2.2.1+1) % 4,by omega⟩),by
    dsimp only;omega⟩
  let Vm : qB n:=⟨(a.1.1,a.1.2.1,⟨(a.1.2.2.1+3) % 4,by omega⟩),by
    dsimp only;omega⟩
  have Ys : Vl≠Vm:=fun e=>by
   have:=c_ (fun c : qB n=>c.1.2.2.1) e;dsimp only[Vl,Vm] at this;omega
  have Yu : (u_ fun b : qB n =>
   (b.1.1.1=ij.1.1+1∧b.1.2.1=ij.2.1+1)∧qI a b) = {Vl,Vm}:=by
   ext b;simp only[xx,mem_insert, qp];constructor
   · rintro ⟨⟨Ez,Em⟩,⟨_,_,hm⟩ | ⟨_,h⟩ | ⟨_,h⟩⟩
     · have eu : b.1.1=a.1.1:=f_ (Ez.trans hu.1.symm)
       have ev : b.1.2.1=a.1.2.1:=f_ (Em.trans hu.2.symm)
       have hb4 : b.1.2.2.1<4:=b.1.2.2.2
       rcases (by clear_value Vl Vm;omega :
           b.1.2.2.1=(a.1.2.2.1+1) % 4∨b.1.2.2.1=(a.1.2.2.1+3) % 4) with h | h
       · exact A_ (s_ (p_ eu (p_ ev (f_ h))))
       · exact B_ (s_ (p_ eu (p_ ev (f_ h))))
     · exfalso;rcases h with ⟨_,_,g⟩|⟨_,_,g⟩<;>omega
     · exfalso;rcases h with ⟨_,_,g⟩|⟨_,_,g⟩<;>omega
   · rintro (rfl | rfl)
     · exact ⟨hu,A_ ⟨rfl,rfl,A_ rfl⟩⟩
     · exact ⟨hu,A_ ⟨rfl,rfl,B_ (by dsimp only[Vm];omega)⟩⟩
  rw[Yu,card_pair Ys]
private lemma zq {V : Type*} [Fintype V] [DecidableEq V]
 (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V)
 (yq : ∀ u ∈ F, ({v ∈ F | G.Adj u v}).card = 2)
 (M : Finset (Sym2 V))
 (Aj : ∀ e ∈ M, e ∈ G.edgeSet)
 (AC : ∀ v : V, ({e ∈ M | v ∈ e}).card = 1) :
 let EF : Finset (Sym2 V) := F.biUnion fun u => ({v ∈ F | G.Adj u v}).image fun v => s(u, v)
 let YD : Finset (Sym2 V) → Finset (Sym2 V) := fun K =>
  if ∀ u ∈ F, ∃ v ∈ F, s(u, v) ∈ K then symmDiff K EF else K
 ((∀ e ∈ YD M, e ∈ G.edgeSet) ∧ ∀ v : V, ({e ∈ YD M | v ∈ e}).card = 1) ∧ YD (YD M) = M := by
 intro EF YD;have jW : ∀ u v : V,s(u,v) ∈ EF ↔ u ∈ F∧v ∈ F∧G.Adj u v:=fun u v=>by
  simp only[EF,mem_biUnion,mem_image,mem_filter,Sym2.eq,Sym2.rel_iff',
   Prod.mk.injEq,Prod.swap_prod_mk]
  constructor
  · rintro ⟨a,ha,b,⟨hb,Ul⟩,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨ha,hb,Ul⟩
    · exact ⟨hb,ha,Ul.symm⟩
  · rintro ⟨hu,hv,UJ⟩;exact ⟨u,hu,v,⟨hv,UJ⟩,A_ ⟨rfl,rfl⟩⟩
 have Zc : ∀ e ∈ EF,e ∈ G.edgeSet:=fun e he=>by
  induction e using Sym2.ind with
  | _ u v=>exact ((jW u v).mp he).2.2
 have Z1 : ∀ u ∈ F,({e ∈ EF | u ∈ e}).card=2:=fun u hu=>by
  have Yu : ({e ∈ EF | u ∈ e})=({v ∈ F | G.Adj u v}).image (fun v=>s(u,v)):=by
   ext e;induction e using Sym2.ind with
   | _ a b =>
    simp only[mem_filter,mem_image,mem_iff,jW,Sym2.eq,
     Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk]
    constructor
    · rintro ⟨⟨ha,hb,Ul⟩,rfl | rfl⟩
      · exact ⟨b,⟨hb,Ul⟩,A_ ⟨rfl,rfl⟩⟩
      · exact ⟨a,⟨ha,Ul.symm⟩,B_ ⟨rfl,rfl⟩⟩
    · rintro ⟨w,⟨hw,FA⟩,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨⟨hu,hw,FA⟩,A_ rfl⟩
      · exact ⟨⟨hw,hu,FA.symm⟩,B_ rfl⟩
  rw[Yu,xk]
  · exact yq u hu
  · intro WT WU h
    rcases eq_iff.mp h with ⟨_,rfl⟩|⟨rfl,rfl⟩<;>rfl
 have XP : ∀ u,u ∉ F → ∀ e ∈ EF,u ∉ e:=fun u hu e he ws=>by
  induction e using Sym2.ind with
  | _ a b =>
   rcases (jW a b).mp he with ⟨ha,hb,_⟩;rcases mem_iff.mp ws with rfl|rfl<;>exact hu ‹_›
 by_cases yv : ∀ u ∈ F,∃ v ∈ F,s(u,v) ∈ M
 · have y8 : YD M=symmDiff M EF:=if_pos yv
   have yx : ∀ u ∈ F,∀ e ∈ M,u ∈ e → e ∈ EF:=fun u hu e he U6=>by
     obtain ⟨v,hv,C1⟩:=yv u hu;have ya:=card_eq_one.mp (AC u);obtain ⟨Vr,he₀⟩:=ya
     have h1 : e=Vr:=qp.mp (he₀▸n_ ⟨he,U6⟩)
     have h2 : s(u,v)=Vr:=qp.mp (he₀▸n_ ⟨C1,mem_mk_left u v⟩)
     rw[h1,← h2,jW];exact ⟨hu,hv,Aj _ C1⟩
   have Ch : ∀ e ∈ symmDiff M EF,e ∈ G.edgeSet:=fun e he=>by
     rcases qq.mp he with ⟨h1,_⟩|⟨h1,_⟩
     · exact Aj e h1
     · exact Zc e h1
   have BW : ∀ u : V,({e ∈ symmDiff M EF | u ∈ e}).card=1:=fun u=>by
     by_cases hu : u ∈ F
     · have QZ : ({e ∈ symmDiff M EF | u ∈ e})=({e ∈ EF | u ∈ e}) \ ({e ∈ M | u ∈ e}):=by
         ext e;simp only[mem_filter,qq,mem_sdiff];constructor
         · rintro ⟨⟨h1,h2⟩ | ⟨h1,h2⟩,U6⟩
           · exact absurd (yx u hu e h1 U6) h2
           · exact ⟨⟨h1,U6⟩,fun ⟨hm,_⟩ => h2 hm⟩
         · rintro ⟨⟨h1,U6⟩,h2⟩
           exact ⟨B_ ⟨h1,fun hm=>h2 ⟨hm,U6⟩⟩,U6⟩
       have KH : ({e ∈ M | u ∈ e}) ⊆ ({e ∈ EF | u ∈ e}):=fun e he=>by
         rcases m_ he with ⟨hm,U6⟩;exact n_ ⟨yx u hu e hm U6,U6⟩
       rw[QZ,Finset.card_sdiff_of_subset KH,Z1 u hu,AC u]
     · have QZ : ({e ∈ symmDiff M EF | u ∈ e})=({e ∈ M | u ∈ e}):=by
         ext e;simp only[mem_filter,qq];constructor
         · rintro ⟨⟨h1,_⟩ | ⟨h1,_⟩,U6⟩
           · exact ⟨h1,U6⟩
           · exact absurd U6 (XP u hu e h1)
         · rintro ⟨h1,U6⟩
           exact ⟨A_ ⟨h1,fun EP=>XP u hu e EP U6⟩,U6⟩
       rw[QZ,AC u]
   have Bk : ∀ u ∈ F,∃ v ∈ F,s(u,v) ∈ symmDiff M EF:=fun u hu=>by
     obtain ⟨e,he⟩:=card_pos.mp (by rw[BW u];omega)
     rcases m_ he with ⟨Bm,U6⟩;have VV : e ∈ EF:=by
       rcases qq.mp Bm with ⟨hm,Dk⟩|⟨EP,_⟩
       · exact absurd (yx u hu e hm U6) Dk
       · exact EP
     induction e using Sym2.ind with
     | _ a b =>
         rcases (jW a b).mp VV with ⟨ha,hb,_⟩;rcases mem_iff.mp U6 with rfl|rfl
         · exact ⟨b,hb,Bm⟩
         · exact ⟨a,ha,by simpa [xg] using Bm⟩
   refine ⟨?_,?_⟩
   · rw[y8];exact ⟨Ch,BW⟩
   · rw[y8];simp only[YD,if_pos Bk,symmDiff_symmDiff_cancel_right]
 · have y8 : YD M=M:=if_neg yv
   refine ⟨?_,?_⟩
   · rw[y8];exact ⟨Aj,AC⟩
   · rw[y8,y8]
private lemma zU {n : ℕ} (hn : 1 ≤ n) (f : F_ n) (M : D_ n) :
 IsDimerCover n (R_ n f M.1) := by
 have h:=zq (G_ n) (W_ n f)
  (fun u hu=>zp hn f hu)
  M.1 (fun e he=>by rcases M.2.1 e he with ⟨a,b,Ul,rfl⟩;exact Ul) M.2.2
 have DL : (W_ n f).biUnion
  (fun u=>({v ∈ W_ n f | (G_ n).Adj u v}).image fun v=>s(u,v)) =
  faceEdges n f:=rfl
 refine ⟨fun e he=>?_,by simpa only[rotateFace,DL] using h.1.2⟩
 have ws : e ∈ (G_ n).edgeSet:=by simpa only[rotateFace,DL] using h.1.1 e he
 induction e using Sym2.ind with | _ a b=>exact ⟨a,b,ws,rfl⟩
private lemma zr {n : ℕ} (hn : 1 ≤ n) (f : F_ n) (M : D_ n) :
 R_ n f (R_ n f M.1) = M.1 := by
 have h:=zq (G_ n) (W_ n f)
  (fun u hu=>zp hn f hu)
  M.1 (fun e he=>by rcases M.2.1 e he with ⟨a,b,Ul,rfl⟩;exact Ul) M.2.2
 have DL : (W_ n f).biUnion
  (fun u=>({v ∈ W_ n f | (G_ n).Adj u v}).image fun v=>s(u,v)) =
  faceEdges n f:=rfl
 have h2:=h.2;simp only[rotateFace,DL] at h2 ⊢;exact h2
private lemma jF (n : ℕ) (M M' : D_ n) : 0 ≤ S_ n M M' := div_nonneg (cast_nonneg _) (cast_nonneg _)
private lemma k1 {n : ℕ} (hn : 1 ≤ n) (M : D_ n) :
 ∑ M' : D_ n, S_ n M M' = 1 := by
 have Q7 : 0 < Fintype.card (F_ n):=by
  rw[k4,sq];exact Nat.add_pos_left (Nat.mul_pos hn hn) _
 have Uh : ∑ M' : D_ n,S_ n M M' = (∑ M' : D_ n,
  ((u_ fun f : F_ n=>R_ n f M.1=M'.1).card:ℝ)) /
  (Fintype.card (F_ n):ℝ):=by
  simp_rw [S_,faceFlipStep,div_eq_mul_inv];rw[← sum_mul]
 have VG : ∑ M' : D_ n, (u_ fun f : F_ n=>R_ n f M.1=M'.1).card=Fintype.card (F_ n):=by
  have h1 : ∀ f : F_ n, (u_ fun M' : D_ n=>R_ n f M.1=M'.1).card=1:=by
   intro f;rw[card_eq_one];refine ⟨⟨R_ n f M.1,zU hn f M⟩,?_⟩
   ext M';simp only[xx,qp, Subtype.ext_iff,eq_comm]
  simp_rw [card_filter];rw[sum_comm];simp_rw [← card_filter,h1,sum_const,card_univ,qb,mul_one]
 rw[Uh,← Nat.cast_sum,VG,div_self (Nat.cast_ne_zero.mpr Q7.ne')]
private lemma zs {n : ℕ} (hn : 1 ≤ n) (M M' : D_ n) :
 S_ n M M' = S_ n M' M := by
 suffices hc : (u_ fun f : F_ n=>R_ n f M.1=M'.1)=(u_ fun f : F_ n=>R_ n f M'.1=M.1) by
  exact c_ (fun S : Finset (F_ n)=>(S.card:ℝ)/(Fintype.card (F_ n):ℝ)) hc
 ext f;simp only[xx];exact ⟨fun h=>by rw[← h,zr hn f M], fun h=>by rw[← h,zr hn f M']⟩
private lemma zt {n : ℕ} (hn : 1 ≤ n) (M M' : D_ n) :
 Y_ n * S_ n M M' = Y_ n * S_ n M' M := by
 exact c_ (Y_ n * ·) (zs hn M M')
private lemma jG (n t : ℕ) :
 xm n t = qG (S_ n) t := by
 induction t with
 | zero=>rfl
 | succ t ih=>ext M M';simp[faceFlipPow,qG,ih]
private def zw (b : Bool) : ℕ := if b then 1 else 0
private def vD (a b : ℤ) : Bool := max a b % 2 == 1
private def x7 (a : ℤ) (b : Bool) : ℤ := if (a % 2 == 0) == b then a + 1 else a - 1
private lemma jT (a : ℤ) (b : Bool) : (x7 a b - a).natAbs = 1 ∧ vD a (x7 a b) = b ∧
 x7 a b % 2 = (a + 1) % 2 := by
 rcases (by omega : a % 2=0∨a % 2=1) with hp|hp<;>cases b <;>
   simp only[x7,vD,hp,beq_iff_eq]<;>refine ⟨?_,?_,?_⟩<;>simp<;>omega
private lemma zx (a : ℤ) {bE bW bN bS : Bool} (CI : zw bE + zw bW = zw bN + zw bS) :
 x7 (x7 a bS) bE = x7 (x7 a bW) bN := by
 have s : ∀ x:ℤ,(x % 2=0 → x7 x true=x+1∧x7 x false=x-1) ∧
  (x % 2=1 → x7 x true=x - 1∧x7 x false=x+1):=fun x =>
  ⟨fun h=>by rw[x7,x7,h];exact ⟨rfl,rfl⟩, fun h=>by rw[x7,x7,h];exact ⟨rfl,rfl⟩⟩
 rcases (by omega : a % 2=0∨a % 2=1) with h|h
 · obtain ⟨p,q⟩:=(s a).1 h;obtain ⟨u,v⟩:=(s (a+1)).2 (by omega)
   obtain ⟨x,y⟩:=(s (a-1)).2 (by omega);cases bE<;>cases bW<;>cases bN<;>cases bS <;>
     first | (dsimp[zw] at CI;omega) | (simp only[p,q,u,y];omega)
 · obtain ⟨p,q⟩:=(s a).2 h;obtain ⟨u,v⟩:=(s (a+1)).1 (by omega)
   obtain ⟨x,y⟩:=(s (a-1)).1 (by omega);cases bE<;>cases bW<;>cases bN<;>cases bS <;>
     first | (dsimp[zw] at CI;omega) | (simp only[p,q,v,x];omega)
private def xH (bE bW bN bS : Bool) (d : Fin 4) : Bool :=
 if d.1 = 0 then bE else if d.1 = 1 then bN else if d.1 = 2 then bW else bS
private lemma kL {bE bW bN bS : Bool} (s : Fin 4 → Bool) (yq : ∀ d : Fin 4,
 zw (xH bE bW bN bS d) + zw (s d) + zw (s ⟨(d.1 + 3) % 4, by omega⟩) = 1) :
 (zw bE + zw bW = zw bN + zw bS) ∧ (∀ t : Fin 4 → Bool, (∀ d : Fin 4,
  zw (xH bE bW bN bS d) + zw (t d) + zw (t ⟨(d.1 + 3) % 4, by omega⟩) = 1) →
  ((bE = false ∧ bW = false ∧ bN = false ∧ bS = false) → s 0 = t 0) → ∀ d : Fin 4, s d = t d) ∧
 (∀ d : Fin 4, xH bE bW bN bS d = false →
  xH bE bW bN bS ⟨(d.1 + 1) % 4, by omega⟩ = false → s d = false →
  bE = false ∧ bW = false ∧ bN = false ∧ bS = false) := by
 have h0 : zw bE+zw (s 0)+zw (s 3)=1:=yq 0
 have h1 : zw bN+zw (s 1)+zw (s 0)=1:=yq 1
 have h2 : zw bW+zw (s 2)+zw (s 1)=1:=yq 2
 have h3 : zw bS+zw (s 3)+zw (s 2)=1:=yq 3
 have DP : ∀ x : Fin 4,x=0∨x=1∨x=2∨x=3:=by
  rintro ⟨_ | _ | _ | _ | k,hk⟩;exacts [A_ rfl,B_ (A_ rfl),
   B_ (B_ (A_ rfl)),B_ (B_ (B_ rfl)),by omega]
 refine ⟨by omega,fun t ht A9 d=>?_,fun d UE UR Uh=>?_⟩
 · have g0 : zw bE+zw (t 0)+zw (t 3)=1:=ht 0
   have g1 : zw bN+zw (t 1)+zw (t 0)=1:=ht 1
   have g2 : zw bW+zw (t 2)+zw (t 1)=1:=ht 2
   have g3 : zw bS+zw (t 3)+zw (t 2)=1:=ht 3
   have e0 : zw (s 0)=zw (t 0):=by
     by_cases hf : bE=false∧bW=false∧bN=false∧bS=false
     · rw[A9 hf]
     · have o : zw true=1:=rfl
       by_cases e : bE=true
       · rw[e,o] at h0 g0;omega
       · by_cases w : bW=true
         · rw[w,o] at h2 g2;omega
         · by_cases p : bN=true
           · rw[p,o] at h1 g1;omega
           · by_cases q : bS=true
             · rw[q,o] at h3 g3;omega
             · exact absurd ⟨e_ e,e_ w, e_ p,e_ q⟩ hf
   have hb : ∀ a b:Bool,zw a=zw b → a=b:=by
     rintro (_ | _) (_ | _) h<;>first | rfl | cases h
   rcases DP d with rfl|rfl|rfl|rfl<;>exact hb _ _ (by omega)
 · have BU : ∀ b:Bool,zw b=0 → b=false:=by rintro (_ | _) h;exacts [rfl,by cases h]
   have z : zw false=0:=rfl
   rcases DP d with rfl|rfl|rfl|rfl
   · change bE=false at UE;change bN=false at UR
     rw[Uh,UE,z] at h0;rw[Uh,UR,z] at h1;exact ⟨UE,BU _ (by omega),UR,BU _ (by omega)⟩
   · change bN=false at UE;change bW=false at UR
     rw[Uh,UE,z] at h1;rw[Uh,UR,z] at h2;exact ⟨BU _ (by omega),UR,UE,BU _ (by omega)⟩
   · change bW=false at UE;change bS=false at UR
     rw[Uh,UE,z] at h2;rw[Uh,UR,z] at h3;exact ⟨BU _ (by omega),UE,BU _ (by omega),UR⟩
   · change bS=false at UE;change bE=false at UR
     rw[Uh,UE,z] at h3;rw[Uh,UR,z] at h0;exact ⟨UR,BU _ (by omega),BU _ (by omega),UE⟩
private def qW {n : ℕ} (c : qB n) : qB n :=
 have hu:=c.1.1.2;have hv:=c.1.2.1.2;have hd:=c.1.2.2.2;have hc:=c.2
 if h0 : c.1.2.2.1 = 0 then ⟨(⟨c.1.1.1 + 1,by omega⟩,c.1.2.1,2),by dsimp[val_two];omega⟩
 else if h1 : c.1.2.2.1 = 1 then ⟨(c.1.1,⟨c.1.2.1.1 + 1,by omega⟩,3),by
     dsimp;have : ((3 : Fin 4) : ℕ) = 3:=rfl;omega⟩
 else if h2 : c.1.2.2.1 = 2 then ⟨(⟨c.1.1.1 - 1,by omega⟩,c.1.2.1,0),by dsimp at hc ⊢;omega⟩
 else ⟨(c.1.1,⟨c.1.2.1.1 - 1,by omega⟩,1),by dsimp at hc ⊢;omega⟩
private lemma zy {n : ℕ} (c : qB n) : (qW c).1.1.1 =
 (if c.1.2.2.1 = 0 then c.1.1.1 + 1 else if c.1.2.2.1 = 2 then c.1.1.1 - 1 else c.1.1.1) ∧
 (qW c).1.2.1.1 = (if c.1.2.2.1 = 1 then c.1.2.1.1 + 1 else if c.1.2.2.1 = 3 then c.1.2.1.1 - 1
  else c.1.2.1.1) ∧
 (qW c).1.2.2.1 = (c.1.2.2.1 + 2) % 4 := by
 have:=c.1.2.2.2
 dsimp only[qB,qW];rcases (zb _ c.1.2.2.2) with
  h | h | h | h
 · rw[dif_pos h];simp only[h];exact ⟨rfl,rfl,rfl⟩
 · rw[dif_neg (by omega),dif_pos h];simp only[h];exact ⟨rfl,rfl,za⟩
 · rw[dif_neg (by omega),dif_neg (by omega),dif_pos h];simp only[h];exact ⟨rfl,rfl,rfl⟩
 · rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
   simp only[h];exact ⟨rfl,rfl,rfl⟩
private lemma kK {n : ℕ} (c : qB n) :
 qW (qW c) = c ∧ qI c (qW c) := by
 obtain ⟨u1,v1,d1⟩:=zy c;obtain ⟨u2,v2,d2⟩:=zy (qW c);have hd:=c.1.2.2.2;rcases c.2 with ⟨_,_,_,_⟩
 rcases (zb _ c.1.2.2.2) with
  h | h | h | h<;>(
  simp only[h] at u1 v1 d1;norm_num at u1 v1 d1
  simp only[d1,u1,v1] at u2 v2 d2;norm_num at u2 v2 d2;exact ⟨s_ (p_ (f_ (by omega))
    (p_ (f_ (by omega)) (f_ (by omega)))),
    by dsimp only[qI];simp only[ext_iff,u1,v1,d1,h];norm_num;
       first | done | omega⟩)
private lemma k3 (n : ℕ) : Nonempty (D_ n) := by
 refine ⟨⟨univ.image fun c : qB n=>s(qA c,qA (qW c)),fun e he=>?_,fun v=>?_⟩⟩
 · rcases i_ he with ⟨c,_,rfl⟩
   exact ⟨_,_,(xP _ _).mpr (kK c).2,rfl⟩
 · set c:=(q9 n).symm v
   have AF : qA c=v:=(q9 n).apply_symm_apply v
   refine card_eq_one.mpr ⟨s(qA c,qA (qW c)),?_⟩
   ext e;simp only[mem_filter,qp];refine ⟨fun ⟨he,E2⟩ => ?_,fun he=>by
     rw[he,← AF];exact ⟨X_ _ (w_ c),mem_mk_left _ _⟩⟩
   rcases i_ he with ⟨a,_,rfl⟩;rcases mem_iff.mp (AF▸E2) with h|h
   · rw[(q9 n).injective h]
   · have hac : a=qW c:=by
       rw[(q9 n).injective h,(kK a).1]
     rw[hac,(kK c).1,xg]
private lemma zP {n : ℕ} (uv : Fin (n - 1) × Fin (n - 1)) (c : qB n) : qA c ∈ W_ n (inr uv) ↔
 c.1.1.1 = uv.1.1 + 1 ∧ c.1.2.1 = uv.2.1 + 1 := by
 rcases c with ⟨⟨u,v,d⟩,h0,h1,h2,h3⟩;dsimp only at h0 h1 h2 h3 ⊢
 dsimp only[W_,faceVertices];simp only[xx];dsimp only[qA,zJ,zK]
 rcases (zb d.1 (by omega)) with hd|hd|hd|hd <;>
   simp only[hd,↓reduceIte]<;>norm_num<;>omega
private lemma zH {n : ℕ} (ij : Fin n × Fin n) (c : qB n) : qA c ∈ W_ n (inl ij) ↔
 (c.1.1.1 = ij.1.1 ∧ c.1.2.1.1 = ij.2.1 ∧ (c.1.2.2.1 = 0 ∨ c.1.2.2.1 = 1)) ∨
 (c.1.1.1 = ij.1.1 + 1 ∧ c.1.2.1.1 = ij.2.1 ∧ (c.1.2.2.1 = 1 ∨ c.1.2.2.1 = 2)) ∨
 (c.1.1.1 = ij.1.1 + 1 ∧ c.1.2.1.1 = ij.2.1 + 1 ∧ (c.1.2.2.1 = 2 ∨ c.1.2.2.1 = 3)) ∨
 (c.1.1.1 = ij.1.1 ∧ c.1.2.1.1 = ij.2.1 + 1 ∧ (c.1.2.2.1 = 3 ∨ c.1.2.2.1 = 0)) := by
 rcases c with ⟨⟨u,v,d⟩,h0,h1,h2,h3⟩;dsimp only at h0 h1 h2 h3 ⊢
 dsimp only[W_,faceVertices];simp only[xx];dsimp only[qA,zJ,zK]
 rcases (zb d.1 (by omega)) with hd|hd|hd|hd <;>
   simp only[hd,↓reduceIte]<;>norm_num<;>omega
private abbrev xD (n u v d : ℕ) : Prop := u ≤ n ∧ v ≤ n ∧ d < 4 ∧
 ¬(u=n∧d=0) ∧ ¬(v=n∧d=1) ∧ ¬(u=0∧d=2) ∧ ¬(v=0∧d=3)
private def zz {n u v d : ℕ} (h : xD n u v d) : qB n :=
 ⟨(⟨u,by have:=h.1;omega⟩,⟨v,by have:=h.2.1;omega⟩,⟨d,h.2.2.1⟩),h.2.2.2⟩
private lemma vG {n : ℕ} (M : D_ n) (c : qB n) :
 ∃! w : qB n, qI c w ∧ s(qA c, qA w) ∈ M.1 := by
 obtain ⟨e,Cf⟩:=card_eq_one.mp (M.2.2 (qA c))
 have X3 : ∀ e',e' ∈ M.1∧qA c ∈ e' ↔ e' = e:=fun e' => by
  simpa only[mem_filter,qp] using Finset.ext_iff.mp Cf e'
 obtain ⟨FV,BE⟩:=(X3 e).mpr rfl;have yL : ∀ e',e' ∈ M.1∧qA c ∈ e' → e' = e:=fun e' => (X3 e').mp
 rcases M.2.1 e FV with ⟨x,y,UX,rfl⟩;have ws : qA c=x∨qA c=y:=mem_iff.mp BE
 let w : qB n:=(q9 n).symm (if qA c=x then y else x)
 have FH : qA w=if qA c=x then y else x:=(q9 n).apply_symm_apply _
 have Uj : s(qA c,qA w)=s(x,y):=by
  rw[FH];rcases ws with rfl|rfl
  · simp
  · rw[if_neg (fun h=>UX.ne h.symm),xg]
 refine ⟨w,⟨(xP c w).mp ?_,Uj▸FV⟩,fun w' ⟨_,GW⟩ => ?_⟩
 · rw[FH]
   rcases ws with rfl|rfl
   · simpa using UX
   · rw[if_neg (fun h=>UX.ne h.symm)];exact (G_ n).adj_symm UX
 · have Yu:=yL _ ⟨GW,mem_mk_left _ _⟩
   rw[← Uj,eq_iff] at Yu;rcases Yu with ⟨_,h⟩|⟨h,_⟩
   · exact (q9 n).injective h
   · exfalso;rw[eq_iff] at Uj
     rcases Uj with ⟨e1,e2⟩|⟨e1,e2⟩
     · exact UX.ne (by rw[← e1,← e2];exact h)
     · exact UX.ne (by rw[← e2,← e1];exact h.symm)
private def xJ {n : ℕ} (u v : ℕ) (hu : u < n) (hv : v ≤ n) : xq n :=
 s(qA (zz (u:=u) (v:=v) (d:=0) ⟨by omega,hv,by omega,by omega⟩),
   qA (zz (u:=u + 1) (v:=v) (d:=2) ⟨by omega,hv,by omega,by omega⟩))
private def xN {n : ℕ} (u v : ℕ) (hu : u ≤ n) (hv : v < n) : xq n :=
 s(qA (zz (u:=u) (v:=v) (d:=1) ⟨hu,by omega,by omega,by omega⟩),
   qA (zz (u:=u) (v:=v + 1) (d:=3) ⟨hu,by omega,by omega,by omega⟩))
private def xU {n : ℕ} (u v d : ℕ) (h1 : xD n u v d) (h2 : xD n u v ((d + 1) % 4)) : Sym2 (V_ n) :=
 s(qA (zz h1),qA (zz h2))
private def mE {n : ℕ} (M : D_ n) (u v : ℕ) : Bool :=
 if h : u < n ∧ v ≤ n then (if xJ u v h.1 h.2 ∈ M.1 then true else false) else true
private def mW {n : ℕ} (M : D_ n) (u v : ℕ) : Bool := if h : 0 < u ∧ u ≤ n ∧ v ≤ n then
 if xJ (u-1) v (by omega) h.2.2 ∈ M.1 then true else false
 else true
private def mN {n : ℕ} (M : D_ n) (u v : ℕ) : Bool :=
 if h : u ≤ n ∧ v < n then (if xN u v h.1 h.2 ∈ M.1 then true else false) else true
private def mS {n : ℕ} (M : D_ n) (u v : ℕ) : Bool := if h : u ≤ n ∧ 0 < v ∧ v ≤ n then
 if xN u (v-1) h.1 (by omega) ∈ M.1 then true else false
 else true
private def ja {n : ℕ} (M : D_ n) (u v : ℕ) (d : Fin 4) : Bool :=
 if h : xD n u v d.1 ∧ xD n u v ((d.1 + 1) % 4) then
  (if xU u v d.1 h.1 h.2 ∈ M.1 then true else false)
 else false
private lemma jI {n : ℕ} (M : D_ n) {u v : ℕ} (hu : u ≤ n) (hv : v ≤ n) (d : Fin 4) :
 zw (xH (mE M u v) (mW M u v) (mN M u v) (mS M u v) d) + zw (ja M u v d) +
  zw (ja M u v ⟨(d.1 + 3) % 4, by omega⟩) = 1 := by
 have hd:=d.2;have Yr : ∀ {a b : qB n},
  a.1.1.1=b.1.1.1 → a.1.2.1.1=b.1.2.1.1 → a.1.2.2.1=b.1.2.2.1 → a=b :=
  fun e1 e2 e3=>s_ (p_ (f_ e1) (p_ (f_ e2) (f_ e3)))
 by_cases AF : xD n u v d.1
 · let c : qB n:=zz AF
   obtain ⟨w,⟨Uj,DE⟩,yL⟩:=vG M c;have yE : ∀ x : qB n,qI c x →
       (s(qA c,qA x) ∈ M.1 ↔ x=w):=fun x hx =>
     ⟨fun hm=>yL x ⟨hx,hm⟩,fun he=>he▸DE⟩
   have V0 : zw (xH (mE M u v) (mW M u v) (mN M u v) (mS M u v) d) =
       if qW c=w then 1 else 0:=by
     obtain ⟨ipu,ipv,ipd⟩:=zy c
     change _=if d.1=0 then u+1 else if d.1=2 then u-1 else u at ipu
     change _=if d.1=1 then v+1 else if d.1=3 then v-1 else v at ipv
     change _=(d.1+2) % 4 at ipd;have hi:=yE (qW c) (kK c).2;have G1:=AF.2.2.2
     have UK : ∀ e : xq n,(e ∈ M.1 ↔ qW c=w) →
         zw (if e ∈ M.1 then true else false)=if qW c=w then 1 else 0 :=
       fun e he=>by
         by_cases g : qW c=w
         · simp[zw,he,g]
         · simp[zw,he,g]
     have QQ : ∀ {q : qB n},q.1.1.1=(qW c).1.1.1 →
         q.1.2.1.1=(qW c).1.2.1.1 → q.1.2.2.1=(qW c).1.2.2.1 → q=qW c:=Yr
     rcases (zb d.1 (by omega)) with gd|gd|gd|gd
     · have UI : u < n:=by omega
       have he : xJ u v UI hv=s(qA c,qA (qW c)):=by
         dsimp only[xJ];congr 2;exacts [Yr rfl rfl gd.symm,
           QQ (by simp only[ipu,gd,↓reduceIte];rfl)
             (by simp only[ipv,gd];rfl) (by rw[ipd,gd];rfl)]
       rw[xH,if_pos gd,mE,dif_pos ⟨UI,hv⟩];exact UK _ (he▸hi)
     · have UF : v < n:=by omega
       have he : xN u v hu UF=s(qA c,qA (qW c)):=by
         dsimp only[xN];congr 2;exacts [Yr rfl rfl gd.symm, QQ (by simp only[ipu,gd];rfl)
             (by simp only[ipv,gd,↓reduceIte];rfl) (by rw[ipd,gd];rfl)]
       rw[xH,if_neg (by omega),if_pos gd,mN,dif_pos ⟨hu,UF⟩];exact UK _ (he▸hi)
     · have UI : 0 < u:=by omega
       have he : xJ (u-1) v (by omega) hv=s(qA c,qA (qW c)):=by
         rw[xg];dsimp only[xJ];congr 2
         exacts [QQ (by rw[ipu,gd];rfl) (by rw[ipv,gd];rfl) (by rw[ipd,gd];rfl),
           Yr (show u - 1+1=u by omega) rfl gd.symm]
       rw[xH,if_neg (by omega),if_neg (by omega),if_pos gd,mW,
           dif_pos ⟨UI,hu,hv⟩];exact UK _ (he▸hi)
     · have UF : 0 < v:=by omega
       have he : xN u (v-1) hu (by omega)=s(qA c,qA (qW c)):=by
         rw[xg];dsimp only[xN];congr 2
         exacts [QQ (by rw[ipu,gd];rfl) (by rw[ipv,gd];rfl) (by rw[ipd,gd];rfl),
           Yr rfl (show v - 1+1=v by omega) gd.symm]
       rw[xH,if_neg (by omega),if_neg (by omega),if_neg (by omega),mS,
           dif_pos ⟨hu,UF,hv⟩];exact UK _ (he▸hi)
   have B2 : zw (ja M u v d) =
       if w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+1) % 4 then 1 else 0:=by
     dsimp only[ja,zw];by_cases h2 : xD n u v ((d.1+1) % 4)
     · have h12 : xD n u v d.1∧xD n u v ((d.1+1) % 4):=⟨AF,h2⟩
       rw[dif_pos h12];have hi : xU u v d.1 h12.1 h12.2 ∈ M.1 ↔
           w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+1) % 4 :=
         (yE (zz h2) (A_ ⟨rfl,rfl,A_ rfl⟩)).trans
           ⟨fun e=>e▸⟨rfl,rfl,rfl⟩,fun ⟨a,b,g⟩ => Yr a.symm b.symm g.symm⟩
       by_cases g : w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+1) % 4<;>simp[hi,g]
     · rw[dif_neg (fun g=>h2 g.2)];change 0=_
       rw[if_neg (by rintro ⟨a,b,g⟩;exact h2 ⟨hu,hv,by omega,by have:=w.2;omega⟩)]
   have Co : zw (ja M u v ⟨(d.1+3) % 4,by omega⟩) =
       if w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+3) % 4 then 1 else 0:=by
     dsimp only[ja,zw];have yU : ((d.1+3) % 4+1) % 4=d.1:=by omega
     by_cases h3 : xD n u v ((d.1+3) % 4)
     · have h32 : xD n u v ((d.1+3) % 4)∧xD n u v (((d.1+3) % 4+1) % 4) :=
         ⟨h3,yU.symm▸AF⟩
       rw[dif_pos h32];have Yu : xU u v ((d.1+3) % 4) h32.1 h32.2=s(qA c,qA (zz h3)):=by
         rw[xg];dsimp[xU];congr 2;exact Yr rfl rfl yU
       have hi : xU u v ((d.1+3) % 4) h32.1 h32.2 ∈ M.1 ↔
           w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+3) % 4:=by
         rw[Yu];exact (yE (zz h3) (A_ ⟨rfl,rfl,B_ yU⟩)).trans
           ⟨fun e=>e▸⟨rfl,rfl,rfl⟩,fun ⟨a,b,g⟩ => Yr a.symm b.symm g.symm⟩
       by_cases g : w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+3) % 4<;>simp[hi,g]
     · rw[dif_neg (fun g=>h3 g.1)];change 0=_
       rw[if_neg (by rintro ⟨a,b,g⟩;exact h3 ⟨hu,hv,by omega,by have:=w.2;omega⟩)]
   rw[V0,B2,Co];obtain ⟨ipu,ipv,ipd⟩:=zy c;have Xb : (qW c).1.1.1≠u∨(qW c).1.2.1.1≠v:=by
     rcases AF.2.2.2 with ⟨_,_,_,_⟩;rw[ipu,ipv]
     change (if d.1=0 then u+1 else if d.1=2 then u-1 else u)≠u ∨
       (if d.1=1 then v+1 else if d.1=3 then v-1 else v)≠v
     split_ifs<;>omega
   have yz : qW c=w → (if qW c=w then 1 else 0) +
       (if w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+1) % 4 then 1 else 0) +
       (if w.1.1.1=u∧w.1.2.1.1=v∧w.1.2.2.1=(d.1+3) % 4 then 1 else 0)=1 :=
     fun BA=>by rw[if_pos BA,if_neg (by rw[← BA];omega),if_neg (by rw[← BA];omega)]
   rcases Uj with ⟨eu,ev,ed|ed⟩|⟨ev,⟨g1,g2,eu⟩|⟨g1,g2,eu⟩⟩ |
       ⟨eu,⟨g1,g2,ev⟩ | ⟨g1,g2,ev⟩⟩
   · have wu : w.1.1.1=u:=(xw eu).symm
     have wv : w.1.2.1.1=v:=(xw ev).symm
     have wd : w.1.2.2.1=(d.1+1) % 4:=ed.symm
     rw[if_neg (fun e=>by rw[e] at Xb;omega),if_pos ⟨wu,wv,wd⟩,if_neg (by omega)]
   · have wu : w.1.1.1=u:=(xw eu).symm
     have wv : w.1.2.1.1=v:=(xw ev).symm
     have wd : w.1.2.2.1=(d.1+3) % 4:=by have:=w.1.2.2.2;change _=d.1 at ed;omega
     rw[if_neg (fun e=>by rw[e] at Xb;omega),if_neg (by omega),if_pos ⟨wu,wv,wd⟩]
   · exact yz (Yr (by rw[ipu,if_pos g1];exact eu.symm)
       (by rw[ipv,g1];exact xw ev) (by rw[ipd,g1,g2]))
   · exact yz (Yr (by rw[ipu,g2];change u - 1=_;change u=_ at eu;omega)
       (by rw[ipv,g2];exact xw ev) (by rw[ipd,g2,g1]))
   · exact yz (Yr (by rw[ipu,g1];exact xw eu)
       (by rw[ipv,if_pos g1];exact ev.symm) (by rw[ipd,g1,g2]))
   · exact yz (Yr (by rw[ipu,g2];exact xw eu)
       (by rw[ipv,g2];change v - 1=_;change v=_ at ev;omega) (by rw[ipd,g2,g1]))
 · have AZ : (u=n∧d.1=0)∨(v=n∧d.1=1)∨(u=0∧d.1=2)∨(v=0∧d.1=3):=by
     dsimp[xD] at AF;omega
   have B2 : ja M u v d=false:=by rw[ja,dif_neg (fun g=>AF g.1)]
   have Co : ja M u v ⟨(d.1+3) % 4,by omega⟩ = false:=by
     rw[ja,dif_neg (fun g=>AF (by
       have h:=g.2;dsimp only at h;rwa [show ((d.1+3) % 4+1) % 4=d.1 by omega] at h))]
   have ho : xH (mE M u v) (mW M u v) (mN M u v) (mS M u v) d=true:=by
     rcases AZ with ⟨rfl,gd⟩|⟨rfl,gd⟩|⟨rfl,gd⟩|⟨rfl,gd⟩<;>simp[xH,gd,mE,mW,mN,mS]
   simp[B2,Co,ho,zw]
private def qE {n : ℕ} (M : D_ n) (i : ℕ) : ℕ → ℤ
 | 0 => if i % 2 = 0 then 2 else 3
 | j + 1 => x7 (qE M i j) (mW M i j)
private lemma jc {n : ℕ} (M : D_ n) (i j : ℕ) :
 qE M i j % 2 = (i + j) % 2 := by
 induction j with
 | zero=>dsimp[qE];split_ifs<;>omega
 | succ j ih =>
  dsimp only[qE];have h:=(jT (qE M i j) (mW M i j)).2.2;push_cast at ih ⊢;omega
private lemma xY {n : ℕ} (M : D_ n) (i j : ℕ) : (qE M i (j + 1) - qE M i j).natAbs = 1 ∧
 vD (qE M i j) (qE M i (j + 1)) = mW M i j :=
 ⟨(jT _ _).1,(jT _ _).2.1⟩
private lemma j0 {n : ℕ} (M : D_ n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n + 1) :
 qE M (i + 1) j = x7 (qE M i j) (mS M i j) := by
 induction j with
 | zero =>
  have hs : mS M i 0=true:=by simp[mS]
  dsimp[qE];rw[hs,x7];rcases (by omega : i % 2=0∨i % 2=1) with h|h <;>
    simp[h,show (i+1) % 2=1-i % 2 by omega]
 | succ j ih =>
  have hw : mW M (i+1) j=mE M i j:=by
   dsimp[mW,mE];by_cases h : i < n
   · rw[dif_pos ⟨by omega,by omega,by omega⟩,dif_pos ⟨h,by omega⟩]
   · rw[dif_neg (by omega),dif_neg (by omega)]
  have hs : mS M i (j+1)=mN M i j:=by
   dsimp[mS,mN];by_cases h : j < n
   · rw[dif_pos ⟨hi,by omega,by omega⟩,dif_pos ⟨hi,h⟩]
   · rw[dif_neg (by omega),dif_neg (by omega)]
  dsimp only[qE];rw[ih (by omega),hw,hs];exact zx _ (kL _ (jI M hi (by omega))).1
private lemma zD {n : ℕ} (M : D_ n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n + 1) :
 (qE M (i + 1) j - qE M i j).natAbs = 1 ∧ vD (qE M i j) (qE M (i + 1) j) = mS M i j := by
 rw[j0 M hi hj];exact ⟨(jT _ _).1,(jT _ _).2.1⟩
private lemma jd {n : ℕ} (A B : D_ n) {i j : ℕ} (hi : i ≤ n + 1) (hj : j ≤ n + 1)
 (AZ : i = 0 ∨ i = n + 1 ∨ j = 0 ∨ j = n + 1) :
 qE A i j = qE B i j := by
 have JR : ∀ k,(k=0∨k=n+1) → ∀ m,qE A k m=qE B k m:=fun k hk m=>by
  induction m with
  | zero=>rfl
  | succ m ih =>
   have hw : ∀ M : D_ n,mW M k m=true:=fun M =>
    dif_neg (by rcases hk with rfl|rfl<;>omega)
   simp only[qE,ih,hw]
 rcases AZ with h|h|rfl|rfl
 · exact JR i (A_ h) j
 · exact JR i (B_ h) j
 · rfl
 · induction i with
   | zero=>exact JR 0 (A_ rfl) (n+1)
   | succ i ih =>
       rw[j0 A (by omega) le_rfl,j0 B (by omega) le_rfl, ih (by omega)]
       have hs : ∀ M : D_ n,mS M i (n+1)=true:=fun M=>dif_neg (by omega)
       rw[hs,hs]
private lemma je {n : ℕ} {A B : D_ n} (AQ : ∀ i ≤ n + 1, ∀ j ≤ n + 1, qE A i j = qE B i j)
 (U3 : ∀ uv : Fin (n - 1) × Fin (n - 1),
  ja A (uv.1.1 + 1) (uv.2.1 + 1) 0 = ja B (uv.1.1 + 1) (uv.2.1 + 1) 0) :
 A = B := by
 have hW : ∀ u ≤ n,∀ v ≤ n,mW A u v=mW B u v:=fun u hu v hv=>by
  rw[← (xY A u v).2,← (xY B u v).2,
   AQ u (by omega) v (by omega),AQ u (by omega) (v+1) (by omega)]
 have hS : ∀ u ≤ n,∀ v ≤ n,mS A u v=mS B u v:=fun u hu v hv=>by
  rw[← (zD A hu (by omega)).2,← (zD B hu (by omega)).2,
      AQ u (by omega) v (by omega),AQ (u+1) (by omega) v (by omega)]
 have hH : ∀ (u v:ℕ) (hu : u < n) (hv : v ≤ n),
  xJ u v hu hv ∈ A.1 ↔ xJ u v hu hv ∈ B.1:=fun u v hu hv=>by
  have h:=hW (u+1) (by omega) v hv;dsimp only[mW] at h;rw[dif_pos ⟨by omega,by omega,hv⟩] at h
  by_cases g1 : xJ u v hu hv ∈ A.1<;>by_cases g2 : xJ u v hu hv ∈ B.1<;>simp_all
 have hV : ∀ (u v:ℕ) (hu : u ≤ n) (hv : v < n),
  xN u v hu hv ∈ A.1 ↔ xN u v hu hv ∈ B.1:=fun u v hu hv=>by
  have h:=hS u hu (v+1) (by omega);dsimp only[mS] at h;rw[dif_pos ⟨hu,by omega,by omega⟩] at h
  by_cases g1 : xN u v hu hv ∈ A.1<;>by_cases g2 : xN u v hu hv ∈ B.1<;>simp_all
 have hE : ∀ u ≤ n,∀ v ≤ n,mE A u v=mE B u v:=fun u _ v _=>by
  dsimp only[mE];by_cases h : u < n∧v ≤ n
  · rw[dif_pos h,dif_pos h];simp only[hH u v h.1 h.2]
  · rw[dif_neg h,dif_neg h]
 have hN : ∀ u ≤ n,∀ v ≤ n,mN A u v=mN B u v:=fun u _ v _=>by
  dsimp only[mN];by_cases h : u ≤ n∧v < n
  · rw[dif_pos h,dif_pos h];simp only[hV u v h.1 h.2]
  · rw[dif_neg h,dif_neg h]
 have FW : ∀ u ≤ n,∀ v ≤ n,∀ d : Fin 4,ja A u v d=ja B u v d:=fun u hu v hv d=>by
  refine (kL (ja A u v) (jI A hu hv)).2.1 (ja B u v)
   (by rw[hE u hu v hv,hW u hu v hv,hN u hu v hv,hS u hu v hv]
       exact jI B hu hv) (fun ⟨e1,e2,e3,e4⟩ => ?_) d
  have hi : 1 ≤ u∧u < n∧1 ≤ v∧v < n:=by
   refine ⟨?_,?_,?_,?_⟩
   · by_contra g;dsimp only[mW] at e2;rw[dif_neg (by omega)] at e2;cases e2
   · by_contra g;dsimp only[mE] at e1;rw[dif_neg (by omega)] at e1;cases e1
   · by_contra g;dsimp only[mS] at e4;rw[dif_neg (by omega)] at e4;cases e4
   · by_contra g;dsimp only[mN] at e3;rw[dif_neg (by omega)] at e3;cases e3
  simpa [show u - 1+1=u by omega,show v - 1+1=v by omega] using
    U3 (⟨u-1,by omega⟩,⟨v-1,by omega⟩)
 have wr : ∀ X Y : D_ n, (∀ u v hu hv,xJ u v hu hv ∈ X.1 → xJ u v hu hv ∈ Y.1) →
  (∀ u v hu hv,xN u v hu hv ∈ X.1 → xN u v hu hv ∈ Y.1) →
  (∀ u ≤ n,∀ v ≤ n,∀ d : Fin 4,ja X u v d=ja Y u v d) → X.1 ⊆ Y.1:=by
  intro X Y gH gV gS e he;rcases X.2.1 e he with ⟨x,y,UX,rfl⟩
  set a:=(q9 n).symm x;set b:=(q9 n).symm y;have hx : x=qA a:=((q9 n).apply_symm_apply x).symm
  have hy : y=qA b:=((q9 n).apply_symm_apply y).symm
  rw[hx,hy] at UX he ⊢
  have Yr : ∀ {p q : qB n},
   p.1.1.1=q.1.1.1 → p.1.2.1.1=q.1.2.1.1 → p.1.2.2.1=q.1.2.2.1 → p=q :=
   fun e1 e2 e3=>s_ (p_ (f_ e1) (p_ (f_ e2) (f_ e3)))
  have AF : ∀ p : qB n,xD n p.1.1.1 p.1.2.1.1 p.1.2.2.1 :=
   fun p=>⟨by omega,by omega,p.1.2.2.2,p.2⟩
  have XD : ∀ p q : qB n,p.1.1=q.1.1 → p.1.2.1=q.1.2.1 → (p.1.2.2.1+1) % 4=q.1.2.2.1 →
   s(qA p,qA q) ∈ X.1 → s(qA p,qA q) ∈ Y.1:=fun p q eu ev ed hm=>by
   have hs:=gS p.1.1.1 (by omega) p.1.2.1.1 (by omega) p.1.2.2
   have v1:=AF p;have v2 : xD n p.1.1.1 p.1.2.1.1 ((p.1.2.2.1+1) % 4):=by
    rw[ed,xw eu,xw ev];exact AF q
   have Yu : xU p.1.1.1 p.1.2.1.1 p.1.2.2.1 v1 v2=s(qA p,qA q):=by
    dsimp[xU];congr 2
    exact Yr (xw eu) (xw ev) ed
   dsimp only[ja] at hs;rw[dif_pos ⟨v1,v2⟩,dif_pos ⟨v1,v2⟩] at hs
   simp only[Yu,hm,↓reduceIte] at hs;by_cases hY : s(qA p,qA q) ∈ Y.1
   · exact hY
   · rw[if_neg hY] at hs;cases hs
  rcases (xP a b).mp UX with
   ⟨eu,ev,ed | ed⟩ | ⟨ev,⟨d1,d2,eu⟩ | ⟨d1,d2,eu⟩⟩ | ⟨eu,⟨d1,d2,ev⟩ | ⟨d1,d2,ev⟩⟩
  · exact XD a b eu ev ed he
  · rw[xg] at he ⊢;exact XD b a eu.symm ev.symm ed he
  · have Yu : s(qA a,qA b) =
        xJ a.1.1.1 a.1.2.1.1 (by have:=b.1.1.2;omega) (by have:=a.1.2.1.2;omega):=by
      dsimp only[xJ];congr 2;exacts [Yr rfl rfl d1,Yr eu (xw ev).symm d2]
    rw[Yu] at he ⊢;exact gH _ _ _ _ he
  · have Yu : s(qA a,qA b) =
        xJ b.1.1.1 b.1.2.1.1 (by have:=a.1.1.2;omega) (by have:=b.1.2.1.2;omega):=by
      rw[xg];dsimp only[xJ];congr 2
      exacts [Yr rfl rfl d1,Yr eu (xw ev) d2]
    rw[Yu] at he ⊢;exact gH _ _ _ _ he
  · have Yu : s(qA a,qA b) =
        xN a.1.1.1 a.1.2.1.1 (by have:=a.1.1.2;omega) (by have:=b.1.2.1.2;omega):=by
      dsimp only[xN];congr 2;exacts [Yr rfl rfl d1,Yr (xw eu).symm ev d2]
    rw[Yu] at he ⊢;exact gV _ _ _ _ he
  · have Yu : s(qA a,qA b) =
        xN b.1.1.1 b.1.2.1.1 (by have:=b.1.1.2;omega) (by have:=a.1.2.1.2;omega):=by
      rw[xg];dsimp only[xN];congr 2
      exacts [Yr rfl rfl d1,Yr (xw eu) ev d2]
    rw[Yu] at he ⊢;exact gV _ _ _ _ he
 exact s_ (Finset.Subset.antisymm
  (wr A B (fun _ _ _ _=>(hH _ _ _ _).mp) (fun _ _ _ _=>(hV _ _ _ _).mp) FW)
  (wr B A (fun _ _ _ _=>(hH _ _ _ _).mpr) (fun _ _ _ _=>(hV _ _ _ _).mpr)
   fun u hu v hv d=>(FW u hu v hv d).symm))
private lemma kJ {n : ℕ} (f : F_ n) (a b : qB n) : s(qA a, qA b) ∈ faceEdges n f ↔
 qA a ∈ W_ n f ∧ qA b ∈ W_ n f ∧ qI a b := by
 simp only[faceEdges,mem_biUnion,mem_image,mem_filter]
 refine ⟨fun ⟨u,hu,v,⟨hv,UU⟩,he⟩ => ?_,fun ⟨ha,hb,wp⟩ => ⟨_,ha,_,⟨hb,(xP a b).mpr wp⟩,rfl⟩⟩
 rcases eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exacts [⟨hu,hv,(xP a b).mp UU⟩,
  ⟨hv,hu,(xP a b).mp ((G_ n).adj_symm UU)⟩]
private lemma jf {n : ℕ} (hn : 1 ≤ n) (M : D_ n) (uv : Fin (n - 1) × Fin (n - 1))
 (X6 : mE M (uv.1.1 + 1) (uv.2.1 + 1) = false ∧ mW M (uv.1.1 + 1) (uv.2.1 + 1) = false ∧
  mN M (uv.1.1 + 1) (uv.2.1 + 1) = false ∧ mS M (uv.1.1 + 1) (uv.2.1 + 1) = false) :
 let M' : D_ n := ⟨R_ n (inr uv) M.1, zU hn (inr uv) M⟩
 (∀ i j, qE M' i j = qE M i j) ∧
 (∀ d : Fin 4, ja M' (uv.1.1 + 1) (uv.2.1 + 1) d = !ja M (uv.1.1 + 1) (uv.2.1 + 1) d) ∧
 (∀ u v, (u, v) ≠ (uv.1.1 + 1, uv.2.1 + 1) → ∀ d : Fin 4, ja M' u v d = ja M u v d) := by
 intro M'
 have:=uv.1.2;have:=uv.2.2
 set u:=uv.1.1+1;set v:=uv.2.1+1;have UB : ∀ x ∈ W_ n (inr uv),
  ∃ y ∈ W_ n (inr uv),s(x,y) ∈ M.1:=by
  intro x hx;set c:=(q9 n).symm x;have Fq : qA c=x:=(q9 n).apply_symm_apply x
  rw[← Fq] at hx ⊢
  obtain ⟨cu,cv⟩:=(zP uv c).mp hx;have yq:=jI M (u:=u) (v:=v) (by omega) (by omega) c.1.2.2
  have ho : xH (mE M u v) (mW M u v) (mN M u v) (mS M u v) c.1.2.2=false:=by
   dsimp only[xH];split_ifs<;>simp only[X6]
  rw[ho] at yq;have Yr : ∀ {a b : qB n},
   a.1.1.1=b.1.1.1 → a.1.2.1.1=b.1.2.1.1 → a.1.2.2.1=b.1.2.2.1 → a=b :=
   fun e1 e2 e3=>s_ (p_ (f_ e1) (p_ (f_ e2) (f_ e3)))
  have YL : ∀ d : Fin 4,ja M u v d=true → ∃ (v1 : xD n u v d.1) (v2 : xD n u v ((d.1+1) % 4)),
   xU u v d.1 v1 v2 ∈ M.1:=fun d hd=>by
   dsimp only[ja] at hd;by_cases Yx : xD n u v d.1∧xD n u v ((d.1+1) % 4)
   · rw[dif_pos Yx] at hd
     by_cases g : xU u v d.1 Yx.1 Yx.2 ∈ M.1
     · exact ⟨Yx.1,Yx.2,g⟩
     · rw[if_neg g] at hd;cases hd
   · rw[dif_neg Yx] at hd;cases hd
  by_cases hs : ja M u v c.1.2.2=true
  · obtain ⟨v1,v2,ws⟩:=YL _ hs
    refine ⟨qA (zz v2),(zP uv _).mpr ⟨rfl,rfl⟩,?_⟩
    have Ax : c=zz v1:=Yr cu cv rfl
    exact (c_ (fun z=>s(qA z,qA (zz v2))) Ax).symm▸ws
  · have Co : ja M u v ⟨(c.1.2.2.1+3) % 4,by omega⟩ = true:=by
      rw[eq_false_of_ne_true hs] at yq;cases g : ja M u v ⟨(c.1.2.2.1+3) % 4,by omega⟩
      · rw[g] at yq;cases yq
      · rfl
    obtain ⟨v1,v2,ws⟩:=YL _ Co;refine ⟨qA (zz v1),(zP uv _).mpr ⟨rfl,rfl⟩,?_⟩
    rw[xg];have Aw : c=zz v2:=Yr cu cv (by have:=c.1.2.2.2;dsimp[zz];omega)
    exact (c_ (fun z=>s(qA (zz v1),qA z)) Aw).symm▸ws
 have y8 : M'.1=symmDiff M.1 (faceEdges n (inr uv)):=if_pos UB
 have hnF : ∀ a b : qB n, ¬(a.1.1.1=u∧a.1.2.1.1=v∧b.1.1.1=u∧b.1.2.1.1=v) →
  (s(qA a,qA b) ∈ M'.1 ↔ s(qA a,qA b) ∈ M.1):=by
  intro a b yf;have BR : s(qA a,qA b) ∉ faceEdges n (inr uv):=by
   rw[kJ,zP,zP];rintro ⟨⟨a1,a2⟩,⟨b1,b2⟩,_⟩;exact yf ⟨a1,a2,b1,b2⟩
  rw[y8,qq];simp only[BR,not_false_eq_true,and_true,false_and,or_false]
 have Kb : ∀ i j,mW M' i j=mW M i j:=fun i j=>by
  dsimp only[mW];by_cases h : 0 < i∧i ≤ n∧j ≤ n
  · rw[dif_pos h,dif_pos h]
    have he : xJ (i-1) j (by omega) h.2.2 ∈ M'.1 ↔
        xJ (i-1) j (by omega) h.2.2 ∈ M.1:=hnF _ _ (by dsimp only[zz];omega)
    by_cases g : xJ (i-1) j (by omega) h.2.2 ∈ M.1<;>simp only[he,g,↓reduceIte]
  · rw[dif_neg h,dif_neg h]
 refine ⟨fun i j=>by induction j with
   | zero=>rfl
   | succ j ih=>simp only[qE,ih,Kb],
   fun d=>?_,fun u' v' Ys d=>?_⟩
 · have UY : xD n u v d.1:=⟨by omega,by omega,d.2,by omega⟩
   have Uq : xD n u v ((d.1+1) % 4):=⟨by omega,by omega,by omega,by omega⟩
   have AB : xU u v d.1 UY Uq ∈ faceEdges n (inr uv):=by
     dsimp[xU];rw[kJ,zP,zP];exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,A_ ⟨rfl,rfl,A_ rfl⟩⟩
   dsimp only[ja];rw[dif_pos ⟨UY,Uq⟩,dif_pos ⟨UY,Uq⟩]
   have yE : xU u v d.1 UY Uq ∈ M'.1 ↔ xU u v d.1 UY Uq ∉ M.1:=by
     rw[y8,qq];simp only[AB,not_true_eq_false,and_false,true_and,false_or]
   by_cases hm : xU u v d.1 UY Uq ∈ M.1 <;>
     simp only[yE,hm,not_true_eq_false,not_false_eq_true,↓reduceIte]<;>rfl
 · dsimp only[ja];by_cases Yx : xD n u' v' d.1∧xD n u' v' ((d.1+1) % 4)
   · rw[dif_pos Yx,dif_pos Yx]
     have he : xU u' v' d.1 Yx.1 Yx.2 ∈ M'.1 ↔ xU u' v' d.1 Yx.1 Yx.2 ∈ M.1 :=
       hnF _ _ (fun ⟨a,b,_,_⟩ => Ys (p_ a b))
     by_cases g : xU u' v' d.1 Yx.1 Yx.2 ∈ M.1<;>simp only[he,g,↓reduceIte]
   · rw[dif_neg Yx,dif_neg Yx]
private def vC {n : ℕ} (A B : D_ n) : Prop := ∃ t : ℕ, 0 < xm n t A B
private lemma k5 {n : ℕ} (A : D_ n) : vC A A := ⟨0, by simp [faceFlipPow]⟩
private lemma jH {n : ℕ} {A B C : D_ n} (h1 : vC A B) (h2 : vC B C) :
 vC A C := by
 rcases h1 with ⟨t1,h1⟩;rcases h2 with ⟨t2,h2⟩;refine ⟨t1+t2,?_⟩
 rw[jG] at h1 h2 ⊢;rw[kM];exact lt_of_lt_of_le (mul_pos h1 h2) (single_le_sum (fun z _=>l_
  (jJ (jF n) t1 A z)
  (jJ (jF n) t2 z C)) (w_ B))
private lemma k6 {n : ℕ} (hn : 1 ≤ n) (M : D_ n) (f : F_ n) :
 vC M ⟨R_ n f M.1, zU hn f M⟩ := by
 refine ⟨1,?_⟩
 have Q7 : 0 < Fintype.card (F_ n):=by
  rw[k4,sq];exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
 have y0 : ∀ K : D_ n,R_ n f M.1=K.1 → 0 < xm n 1 M K :=
  fun K hK=>by
   dsimp only[xm,faceFlipPow];rw[sum_eq_single M (fun J _ hJ=>by rw[if_neg hJ.symm,zero_mul])
     (fun h=>absurd (w_ M) h),if_pos rfl,one_mul]
   exact div_pos (cast_pos.mpr (card_pos.mpr
    ⟨f,(xz hK)⟩)) (cast_pos.mpr Q7)
 exact y0 _ rfl
private lemma k2 {n : ℕ} (hn : 1 ≤ n) :
 z5 (S_ n) (fun _ : D_ n => Y_ n) := by
 have : Nonempty (D_ n):=k3 n
 refine ⟨jF n,k1 hn, fun _=>inv_pos.mpr (cast_pos.mpr Fintype.card_pos),?_,zt hn⟩
 simp only[uniformDimer,sum_const,card_univ,nsmul_eq_mul]
 exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
private lemma jg {n : ℕ} (hn : 1 ≤ n) {A B : D_ n} (h : vC A B) :
 vC B A := by
 rcases h with ⟨t,ht⟩;refine ⟨t,?_⟩
 rcases Nat.eq_zero_or_pos t with rfl|htp
 · dsimp only[xm,faceFlipPow] at ht ⊢
   by_cases e : A=B
   · subst e;exact ht
   · rw[if_neg e] at ht;linarith
 · have YX:=k9 (k2 hn) t B A
   have y0 : (0:ℝ) < Y_ n:=inv_pos.mpr (cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨A⟩))
   rw[← jG] at YX
   rwa [mul_left_cancel₀ y0.ne' YX]
private lemma k7 {n : ℕ} (hn : 1 ≤ n) : ∀ (k : ℕ) (A B : D_ n),
 (∀ i ≤ n + 1, ∀ j ≤ n + 1, qE A i j = qE B i j) → (u_ fun uv : Fin (n - 1) × Fin (n - 1) =>
  ja A (uv.1.1 + 1) (uv.2.1 + 1) 0 ≠ ja B (uv.1.1 + 1) (uv.2.1 + 1) 0).card ≤ k →
 vC A B
 | 0, A, B, AQ, U5 => by
  have Yu : A = B := je AQ fun uv => by
   by_contra Ys
   have y0 : 0<(u_ fun pq : Fin (n-1) × Fin (n-1) =>
    ja A (pq.1.1+1) (pq.2.1+1) 0≠ja B (pq.1.1+1) (pq.2.1+1) 0).card :=
    card_pos.mpr ⟨uv,(xz Ys)⟩
   omega
  exact Yu▸k5 A
 | k+1,A,B,AQ,U5=>by
  set D:=u_ fun uv : Fin (n-1) × Fin (n-1) =>
   ja A (uv.1.1+1) (uv.2.1+1) 0≠ja B (uv.1.1+1) (uv.2.1+1) 0
  by_cases Ys : D.Nonempty
  · rcases Ys with ⟨uv,UJ⟩
    have yw : ja A (uv.1.1+1) (uv.2.1+1) 0≠ja B (uv.1.1+1) (uv.2.1+1) 0:=(m_ UJ).2
    set u:=uv.1.1+1;set v:=uv.2.1+1
    have:=uv.1.2;have:=uv.2.2
    have hW : ∀ i ≤ n,∀ j ≤ n,mW A i j=mW B i j:=fun i hi j hj=>by
      rw[← (xY A i j).2,← (xY B i j).2,
          AQ i (by omega) j (by omega),AQ i (by omega) (j+1) (by omega)]
    have hS : ∀ i ≤ n,∀ j ≤ n,mS A i j=mS B i j:=fun i hi j hj=>by
      rw[← (zD A hi (by omega)).2,← (zD B hi (by omega)).2,
          AQ i (by omega) j (by omega),AQ (i+1) (by omega) j (by omega)]
    have hE : mE A u v=mE B u v:=by
      have h:=hW (u+1) (by omega) v (by omega)
      simpa [mE,mW,show u < n by omega,show v ≤ n by omega,show u+1 ≤ n by omega] using h
    have hN : mN A u v=mN B u v:=by
      have h:=hS u (by omega) (v+1) (by omega)
      simpa [mN,mS,show u ≤ n by omega,show v < n by omega,show v+1 ≤ n by omega] using h
    have X6 :
        mE A u v=false∧mW A u v=false∧mN A u v=false∧mS A u v=false:=by
      by_contra BR
      exact yw ((kL (ja A u v) (jI A (by omega) (by omega))).2.1
        (ja B u v) (by rw[hE,hW u (by omega) v (by omega),hN,
          hS u (by omega) v (by omega)];exact jI B (by omega) (by omega))
        (fun hf=>absurd hf BR) 0)
    obtain ⟨EE,Qw,B7⟩:=jf hn A uv X6;set A' : D_ n:=⟨R_ n (inr uv) A.1,zU hn (inr uv) A⟩
    refine jH (k6 hn A (inr uv))
      (k7 hn k A' B (fun i hi j hj=>(EE i j).trans (AQ i hi j hj)) ?_)
    have wr : (u_ fun pq : Fin (n-1) × Fin (n-1) =>
        ja A' (pq.1.1+1) (pq.2.1+1) 0≠ja B (pq.1.1+1) (pq.2.1+1) 0) ⊆
        D.erase uv:=by
      intro pq Bb;have hp:=(m_ Bb).2;by_cases he : pq=uv
      · subst he;exfalso;apply hp;rw[Qw 0]
        cases g1 : ja A u v 0<;>cases g2 : ja B u v 0<;>simp_all
      · refine mem_erase.mpr ⟨he,(xz (?_))⟩
        rwa [← B7 (pq.1.1+1) (pq.2.1+1) (fun e=>he (p_
          (f_ (by have:=c_ fst e;dsimp at this;omega))
          (f_ (by have:=c_ snd e;dsimp at this;omega)))) 0]
    have AJ:=(card_le_card wr).trans (H_ (card_erase_of_mem UJ))
    have y0 : 0 < D.card:=card_pos.mpr ⟨uv,UJ⟩
    omega
  · rw[not_nonempty_iff_eq_empty] at Ys
    exact k7 hn 0 A B AQ (by change D.card≤0;rw[Ys];simp)
private lemma jh {n : ℕ} (hn : 1 ≤ n) (A : D_ n) (ij : Fin n × Fin n)
 (hS : qE A (ij.1.1 + 1) ij.2.1 = qE A (ij.1.1 + 1) (ij.2.1 + 1) - 1)
 (hN : qE A (ij.1.1 + 1) (ij.2.1 + 2) = qE A (ij.1.1 + 1) (ij.2.1 + 1) - 1)
 (hW : qE A ij.1.1 (ij.2.1 + 1) = qE A (ij.1.1 + 1) (ij.2.1 + 1) - 1)
 (hE : qE A (ij.1.1 + 2) (ij.2.1 + 1) = qE A (ij.1.1 + 1) (ij.2.1 + 1) - 1) :
 ∃ A' : D_ n, vC A A' ∧ qE A' (ij.1.1 + 1) (ij.2.1 + 1) = qE A (ij.1.1 + 1) (ij.2.1 + 1) - 2 ∧
  ∀ p ≤ n + 1, ∀ q ≤ n + 1, (p, q) ≠ (ij.1.1 + 1, ij.2.1 + 1) → qE A' p q = qE A p q := by
 set i:=ij.1.1;set j:=ij.2.1;have hi:=ij.1.2;have hj:=ij.2.2;set h0:=qE A (i+1) (j+1)
 let W7:Bool:=h0 % 2 == 1
 have QK : mW A (i+1) j=W7∧mW A (i+1) (j+1)=W7 ∧
  mS A i (j+1)=W7∧mS A (i+1) (j+1)=W7:=by
  rw[← (xY A (i+1) j).2,← (xY A (i+1) (j+1)).2,
   ← (zD A (i:=i) (j:=j+1) (by omega) (by omega)).2,
   ← (zD A (i:=i+1) (j:=j+1) (by omega) (by omega)).2]
  change vD (qE A (i+1) j) h0=W7∧vD h0 (qE A (i+1) (j+2))=W7 ∧
   vD (qE A i (j+1)) h0=W7∧vD h0 (qE A (i+2) (j+1))=W7
  rw[hS,hN,hW,hE];dsimp[vD,W7];have m1 : max (h0-1) h0=h0:=max_eq_right (by omega)
  have m2 : max h0 (h0-1)=h0:=max_eq_left (by omega)
  rw[m1,m2];exact ⟨rfl,rfl,rfl,rfl⟩
 have Kg : ∃ K : D_ n,vC A K∧(∀ p q,qE K p q=qE A p q) ∧
  (if W7 then xJ i j hi (by omega) ∈ K.1∧xJ i (j+1) hi (by omega) ∈ K.1 ∧
      xN i j (by omega) hj ∈ K.1∧xN (i+1) j (by omega) hj ∈ K.1
   else ja K i j 0=true∧ja K (i+1) j 1=true ∧
      ja K (i+1) (j+1) 2=true∧ja K i (j+1) 3=true):=by
  by_cases hp : W7=true
  · refine ⟨A,k5 A,fun _ _=>rfl,?_⟩
    rw[if_pos hp];rw[hp] at QK;rcases QK with ⟨b1,b2,b3,b4⟩
    dsimp only[mW] at b1 b2;dsimp only[mS] at b3 b4;rw[dif_pos ⟨by omega,by omega,by omega⟩] at b1
    rw[dif_pos ⟨by omega,by omega,by omega⟩] at b2;rw[dif_pos ⟨by omega,by omega,by omega⟩] at b3
    rw[dif_pos ⟨by omega,by omega,by omega⟩] at b4
    simp only[Nat.add_sub_cancel,ite_eq_left_iff,qa,imp_false, O_] at b1 b2 b3 b4
    exact ⟨b1,b2,b3,b4⟩
  · simp only[Bool.not_eq_true] at hp
    have ya : ∀ K : D_ n,(∀ p q,qE K p q=qE A p q) →
        ∀ (u v:ℕ) (hu : u ≤ n) (hv : v ≤ n) (d : Fin 4),
        xH (mE K u v) (mW K u v) (mN K u v) (mS K u v) d=false →
        xH (mE K u v) (mW K u v) (mN K u v) (mS K u v)
          ⟨(d.1+1) % 4,by omega⟩ = false →
        ∃ K' : D_ n,vC K K' ∧ (∀ p q,qE K' p q=qE A p q)∧ja K' u v d=true ∧
          (∀ u' v',(u',v')≠(u,v) → ∀ d',ja K' u' v' d' = ja K u' v' d'):=by
      intro K US u v hu hv d Dl Di;by_cases Uh : ja K u v d=true
      · exact ⟨K,k5 K,US,Uh,fun _ _ _ _=>rfl⟩
      · simp only[Bool.not_eq_true] at Uh
        have Gk:=(kL (ja K u v) (jI K hu hv)).2.2 d Dl Di Uh
        have K5 : 1 ≤ u∧u < n∧1 ≤ v∧v < n:=by
          rcases Gk with ⟨e1,e2,e3,e4⟩;refine ⟨?_,?_,?_,?_⟩
          · by_contra g;dsimp only[mW] at e2;rw[dif_neg (by omega)] at e2;cases e2
          · by_contra g;dsimp only[mE] at e1;rw[dif_neg (by omega)] at e1;cases e1
          · by_contra g;dsimp only[mS] at e4;rw[dif_neg (by omega)] at e4;cases e4
          · by_contra g;dsimp only[mN] at e3;rw[dif_neg (by omega)] at e3;cases e3
        let uv : Fin (n-1) × Fin (n-1):=(⟨u-1,by omega⟩,⟨v-1,by omega⟩)
        have UJ : uv.1.1+1=u∧uv.2.1+1=v:=⟨by dsimp[uv];omega,by dsimp[uv];omega⟩
        obtain ⟨h1,h2,h3⟩:=jf hn K uv (by rwa [UJ.1,UJ.2])
        refine ⟨_,k6 hn K (inr uv),fun p q=>(h1 p q).trans (US p q),
          by rw[← UJ.1,← UJ.2] at Uh ⊢;rw[h2 d,Uh];rfl,
          fun u' v' Ys d' => h3 u' v' (by rwa [UJ.1,UJ.2]) d'⟩
    have yn : ∀ K : D_ n,(∀ p q,qE K p q=qE A p q) →
        mE K i j=false∧mN K i j=false∧mN K (i+1) j=false ∧
        mW K (i+1) j=false∧mW K (i+1) (j+1)=false∧mS K (i+1) (j+1)=false ∧
        mS K i (j+1)=false∧mE K i (j+1)=false:=fun K US=>by
      have Yc : mW K (i+1) j=false:=by
        rw[← (xY K (i+1) j).2,US,US,(xY A (i+1) j).2, QK.1,hp]
      have Ya : mW K (i+1) (j+1)=false:=by
        rw[← (xY K (i+1) (j+1)).2,US,US, (xY A (i+1) (j+1)).2,QK.2.1,hp]
      have Ye : mS K i (j+1)=false:=by
        rw[← (zD K (by omega) (by omega)).2,US,US, (zD A (by omega) (by omega)).2,QK.2.2.1,hp]
      have Y9 : mS K (i+1) (j+1)=false:=by
        rw[← (zD K (by omega) (by omega)).2,US,US, (zD A (by omega) (by omega)).2,QK.2.2.2,hp]
      have eEW : ∀ y (hy : y ≤ n),mE K i y=mW K (i+1) y:=fun y hy=>by
        dsimp only[mE,mW];rw[dif_pos ⟨hi,hy⟩,dif_pos ⟨by omega,by omega,hy⟩];rfl
      have eNS : ∀ x (hx : x ≤ n),mN K x j=mS K x (j+1):=fun x hx=>by
        dsimp only[mN,mS];rw[dif_pos ⟨hx,hj⟩,dif_pos ⟨hx,by omega,by omega⟩];rfl
      have Yg:=eEW j (by omega);have Yf:=eEW (j+1) (by omega)
      have Yj:=eNS i (by omega);have Yk:=eNS (i+1) (by omega)
      exact ⟨Yg.trans Yc,Yj.trans Ye,Yk.trans Y9,Yc,Ya,Y9,Ye,Yf.trans Ya⟩
    have b0:=yn A (fun _ _=>rfl)
    obtain ⟨K1,r1,h1,s1,_⟩:=ya A (fun _ _=>rfl) i j (by omega) (by omega) 0
      b0.1 b0.2.1
    have b1:=yn K1 h1;obtain ⟨K2,r2,h2,s2,o2⟩:=ya K1 h1 (i+1) j (by omega) (by omega) 1
      b1.2.2.1 b1.2.2.2.1
    have b2:=yn K2 h2;obtain ⟨K3,r3,h3,s3,o3⟩:=ya K2 h2 (i+1) (j+1) (by omega) (by omega) 2
      b2.2.2.2.2.1 b2.2.2.2.2.2.1
    have b3:=yn K3 h3;obtain ⟨K4,r4,h4,s4,o4⟩:=ya K3 h3 i (j+1) (by omega) (by omega) 3
      (by dsimp only[xH];rw[za];exact b3.2.2.2.2.2.2.1)
      (by simp only[xH,za];exact b3.2.2.2.2.2.2.2)
    clear ya yn b0 b1 b2 b3;refine ⟨K4,jH r1 (jH r2 (jH r3 r4)),h4,?_⟩
    rw[if_neg (by rw[hp];exact false_ne_true)]
    have ne : ∀ {a b c d : ℕ},a≠c∨b≠d → (a,b)≠(c,d):=by
      rintro a b c d (g | g) e;exacts [g (c_ fst e),g (c_ snd e)]
    refine ⟨?_,?_,?_,s4⟩
    · rw[o4 _ _ (ne (B_ (by omega))),o3 _ _ (ne (A_ (by omega))), o2 _ _ (ne (A_ (by omega))),s1]
    · rw[o4 _ _ (ne (A_ (by omega))),o3 _ _ (ne (B_ (by omega))),s2]
    · rw[o4 _ _ (ne (A_ (by omega))),s3]
 obtain ⟨K,Ga,US,j5⟩:=Kg;have UB : ∀ x ∈ W_ n (inl ij), ∃ y ∈ W_ n (inl ij),s(x,y) ∈ K.1:=by
  intro x hx;set c:=(q9 n).symm x;rw[← (q9 n).apply_symm_apply x] at hx ⊢
  have ws:=(zH ij c).mp hx;have Yr : ∀ {a b : qB n},
   a.1.1.1=b.1.1.1 → a.1.2.1.1=b.1.2.1.1 → a.1.2.2.1=b.1.2.2.1 → a=b :=
   fun e1 e2 e3=>s_ (p_ (f_ e1) (p_ (f_ e2) (f_ e3)))
  have yN : ∀ {p q : qB n},s(qA p,qA q) ∈ K.1 → qA p ∈ W_ n (inl ij) →
   qA q ∈ W_ n (inl ij) → (c=p∨c=q) → ∃ y ∈ W_ n (inl ij),s(qA c,y) ∈ K.1:=by
   rintro p q hm hp hq (rfl | rfl)
   · exact ⟨_,hq,hm⟩
   · exact ⟨_,hp,by rwa [xg]⟩
  have fo : ∀ p : qB n, ((p.1.1.1=i∧p.1.2.1.1=j∧(p.1.2.2.1=0∨p.1.2.2.1=1)) ∨
   (p.1.1.1=i+1∧p.1.2.1.1=j∧(p.1.2.2.1=1∨p.1.2.2.1=2)) ∨
   (p.1.1.1=i+1∧p.1.2.1.1=j+1∧(p.1.2.2.1=2∨p.1.2.2.1=3)) ∨
   (p.1.1.1=i∧p.1.2.1.1=j+1∧(p.1.2.2.1=3∨p.1.2.2.1=0))) →
   qA p ∈ W_ n (inl ij) :=
   fun p=>(zH ij p).mpr
  by_cases hp : W7=true
  · rw[if_pos hp] at j5;rcases j5 with ⟨e1,e2,e3,e4⟩
    rcases ws with ⟨a,b,g|g⟩|⟨a,b,g|g⟩|⟨a,b,g|g⟩|⟨a,b,g|g⟩
    · exact yN e1 (fo _ (A_ ⟨rfl,rfl,A_ rfl⟩))
        (fo _ (B_ (A_ ⟨rfl,rfl,B_ rfl⟩))) (A_ (Yr a b g))
    · exact yN e3 (fo _ (A_ ⟨rfl,rfl,B_ rfl⟩))
        (fo _ (B_ (B_ (B_ ⟨rfl,rfl,A_ rfl⟩)))) (A_ (Yr a b g))
    · exact yN e4 (fo _ (B_ (A_ ⟨rfl,rfl,A_ rfl⟩)))
        (fo _ (B_ (B_ (A_ ⟨rfl,rfl,B_ rfl⟩)))) (A_ (Yr a b g))
    · exact yN e1 (fo _ (A_ ⟨rfl,rfl,A_ rfl⟩))
        (fo _ (B_ (A_ ⟨rfl,rfl,B_ rfl⟩))) (B_ (Yr a b g))
    · exact yN e2 (fo _ (B_ (B_ (B_ ⟨rfl,rfl,B_ rfl⟩))))
        (fo _ (B_ (B_ (A_ ⟨rfl,rfl,A_ rfl⟩)))) (B_ (Yr a b g))
    · exact yN e4 (fo _ (B_ (A_ ⟨rfl,rfl,A_ rfl⟩)))
        (fo _ (B_ (B_ (A_ ⟨rfl,rfl,B_ rfl⟩)))) (B_ (Yr a b g))
    · exact yN e3 (fo _ (A_ ⟨rfl,rfl,B_ rfl⟩))
        (fo _ (B_ (B_ (B_ ⟨rfl,rfl,A_ rfl⟩)))) (B_ (Yr a b g))
    · exact yN e2 (fo _ (B_ (B_ (B_ ⟨rfl,rfl,B_ rfl⟩))))
        (fo _ (B_ (B_ (A_ ⟨rfl,rfl,A_ rfl⟩)))) (A_ (Yr a b g))
  · rw[if_neg hp] at j5;rcases j5 with ⟨s1,s2,s3,s4⟩
    have YL : ∀ {u v : ℕ} {d : Fin 4},ja K u v d=true →
        ∃ (v1 : xD n u v d.1) (v2 : xD n u v ((d.1+1) % 4)),
          xU u v d.1 v1 v2 ∈ K.1:=fun {u v d} hs=>by
      dsimp only[ja] at hs;by_cases Yx : xD n u v d.1∧xD n u v ((d.1+1) % 4)
      · rw[dif_pos Yx] at hs;refine ⟨Yx.1,Yx.2,?_⟩
        by_cases g : xU u v d.1 Yx.1 Yx.2 ∈ K.1
        · exact g
        · rw[if_neg g] at hs;cases hs
      · rw[dif_neg Yx] at hs;cases hs
    obtain ⟨_,_,m1⟩:=YL s1;obtain ⟨_,_,m2⟩:=YL s2;obtain ⟨_,_,m3⟩:=YL s3;obtain ⟨_,_,m4⟩:=YL s4
    rcases ws with ⟨a,b,g⟩|⟨a,b,g⟩|⟨a,b,g⟩|⟨a,b,g⟩
    · exact yN m1 (fo _ (A_ ⟨rfl,rfl,A_ rfl⟩))
        (fo _ (A_ ⟨rfl,rfl,B_ rfl⟩)) (g.imp (Yr a b) (Yr a b))
    · exact yN m2 (fo _ (B_ (A_ ⟨rfl,rfl,A_ rfl⟩)))
        (fo _ (B_ (A_ ⟨rfl,rfl,B_ rfl⟩))) (g.imp (Yr a b) (Yr a b))
    · exact yN m3 (fo _ (B_ (B_ (A_ ⟨rfl,rfl,A_ rfl⟩))))
        (fo _ (B_ (B_ (A_ ⟨rfl,rfl,B_ rfl⟩)))) (g.imp (Yr a b) (Yr a b))
    · exact yN m4 (fo _ (B_ (B_ (B_ ⟨rfl,rfl,A_ rfl⟩))))
        (fo _ (B_ (B_ (B_ ⟨rfl,rfl,B_ rfl⟩)))) (g.imp (Yr a b) (Yr a b))
 set A' : D_ n:=⟨R_ n (inl ij) K.1,zU hn (inl ij) K⟩
 have y8 : A'.1=symmDiff K.1 (faceEdges n (inl ij)):=if_pos UB
 have Zw : ∀ (u v:ℕ) (hu : u < n) (hv : v ≤ n),
  xJ u v hu hv ∈ faceEdges n (inl ij) ↔ u=i∧(v=j∨v=j+1):=by
  intro u v hu hv;dsimp only[xJ];rw[kJ,zH,zH];refine ⟨fun ⟨h1,_,_⟩ => ?_,?_⟩
  · dsimp only[zz] at h1
    rcases h1 with ⟨rfl,rfl,_⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨rfl,rfl,_⟩<;>omega
  · rintro ⟨rfl,rfl | rfl⟩
    · exact ⟨A_ ⟨rfl,rfl,A_ rfl⟩,B_ (A_ ⟨rfl,rfl,B_ rfl⟩), B_ (A_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩)⟩
    · exact ⟨B_ (B_ (B_ ⟨rfl,rfl,B_ rfl⟩)), B_ (B_ (A_ ⟨rfl,rfl,A_ rfl⟩)),
        B_ (A_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩)⟩
 have KI : ∀ (u v:ℕ) (hu : u ≤ n) (hv : v < n),
  xN u v hu hv ∈ faceEdges n (inl ij) ↔ (u=i∨u=i+1)∧v=j:=by
  intro u v hu hv;dsimp only[xN];rw[kJ,zH,zH];refine ⟨fun ⟨h1,_,_⟩ => ?_,?_⟩
  · dsimp only[zz] at h1
    rcases h1 with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨_,_,h⟩|⟨_,_,h⟩<;>omega
  · rintro ⟨rfl | rfl,rfl⟩
    · exact ⟨A_ ⟨rfl,rfl,B_ rfl⟩,B_ (B_ (B_ ⟨rfl,rfl,A_ rfl⟩)), B_ (B_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩)⟩
    · exact ⟨B_ (A_ ⟨rfl,rfl,A_ rfl⟩), B_ (B_ (A_ ⟨rfl,rfl,B_ rfl⟩)),
        B_ (B_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩)⟩
 have AH : ∀ p q,mW A' p q =
  if p=i+1∧(q=j∨q=j+1) then !mW K p q else mW K p q:=fun p q=>by
  dsimp only[mW];by_cases h1 : 0 < p∧p ≤ n∧q ≤ n
  · rw[dif_pos h1,dif_pos h1]
    by_cases h2 : p=i+1∧(q=j∨q=j+1)
    · rw[if_pos h2]
      have AB:=(Zw (p-1) q (by omega) h1.2.2).mpr ⟨by omega,h2.2⟩
      rw[y8];by_cases hm : xJ (p-1) q (by omega) h1.2.2 ∈ K.1
      · rw[if_pos hm,if_neg fun g=>(qq.mp g).elim (fun a=>a.2 AB) (fun a=>a.2 hm)];rfl
      · rw[if_neg hm,if_pos (qq.mpr (B_ ⟨AB,hm⟩))];rfl
    · rw[if_neg h2,y8]
      have AB : xJ (p-1) q (by omega) h1.2.2 ∉ faceEdges n (inl ij):=by
        rw[Zw];omega
      exact if_congr ⟨fun g=>(qq.mp g).elim And.left fun a=>absurd a.1 AB,
        fun m=>qq.mpr (A_ ⟨m,AB⟩)⟩ rfl rfl
  · rw[dif_neg h1,dif_neg h1,if_neg (by omega)]
 have hSk : mS A' i (j+2)=mS K i (j+2):=by
  dsimp only[mS];by_cases h : i ≤ n∧0 < j+2∧j+2 ≤ n
  · rw[dif_pos h,dif_pos h]
    have AB : xN i (j+1) h.1 (by omega) ∉ faceEdges n (inl ij):=by rw[KI];omega
    rw[y8];exact if_congr ⟨fun g=>(qq.mp g).elim And.left
      fun a=>absurd a.1 AB,fun m=>qq.mpr (A_ ⟨m,AB⟩)⟩ rfl rfl
  · rw[dif_neg h,dif_neg h]
 have hcN : ∀ p,p≠i+1 → ∀ q,qE A' p q=qE A p q:=fun p hp q=>by
  induction q with
  | zero=>rfl
  | succ q ih =>
   rw[qE,ih,AH,if_neg (show ¬(p=i+1∧(q=j∨q=j+1)) by omega), ← US p q,← qE,US]
 have Xm : ∀ q ≤ j,qE A' (i+1) q=qE A (i+1) q:=fun q hq=>by
  induction q with
  | zero=>rfl
  | succ q ih =>
   rw[qE,ih (by omega),AH, if_neg (show ¬(i+1=i+1∧(q=j∨q=j+1)) by omega),
       ← US (i+1) q,← qE,US]
 have DJ : qE A' (i+1) (j+1)=h0 - 2:=by
  rw[qE,Xm j le_rfl,AH,if_pos ⟨rfl,A_ rfl⟩];have VN : mW K (i+1) j=mW A (i+1) j:=by
   rw[← (xY K (i+1) j).2,US,US,(xY A (i+1) j).2]
  have JT : h0=x7 (qE A (i+1) j) (mW A (i+1) j):=rfl
  rw[VN];rw[hS] at JT ⊢
  dsimp[x7] at JT ⊢
  cases g : ((h0-1) % 2 == 0) == mW A (i+1) j
  · rw[if_neg (b_ g)] at JT;omega
  · have gn : (((h0-1) % 2 == 0) == !mW A (i+1) j)=false:=by
      revert g;cases ((h0-1) % 2 == 0)<;>cases mW A (i+1) j <;>
        intro g<;>first | rfl | cases g
    rw[if_neg (b_ gn)];omega
 have JY : ∀ d,j+2+d ≤ n+1 →
  qE A' (i+1) (j+2+d)=qE A (i+1) (j+2+d):=fun d hd=>by
  induction d with
  | zero =>
   simp only[add_zero];rw[j0 A' (by omega) (by omega),hcN i (by omega) (j+2),hSk,
       ← US i (j+2),← j0 K (by omega) (by omega),US]
  | succ d ih =>
   rw[show j+2+(d+1)=(j+2+d)+1 by omega,qE,ih (by omega),AH,
       if_neg (show ¬(i+1=i+1∧(j+2+d=j∨j+2+d=j+1)) by omega),
       ← US (i+1) (j+2+d),← qE,US]
 refine ⟨A',jH Ga (k6 hn K (inl ij)),DJ,fun p hp q hq Ys=>?_⟩
 by_cases DO : p=i+1
 · subst DO
   by_cases Fo : q ≤ j
   · exact Xm q Fo
   · have FN : j+2 ≤ q:=by
       by_cases e : q=j+1;exacts [absurd (e▸rfl) Ys,by omega]
     simpa [show j+2+(q - (j+2))=q by omega] using JY (q - (j+2)) (by omega)
 · exact hcN p DO q
private lemma ji {n : ℕ} (hn : 1 ≤ n) (M M' : D_ n) :
 ∃ t : ℕ, 0 < xm n t M M' := by
 let Wj : D_ n → D_ n → ℕ:=fun A B => ∑ ij : Fin n × Fin n,(qE A (ij.1.1+1) (ij.2.1+1) -
  qE B (ij.1.1+1) (ij.2.1+1)).natAbs
 suffices hgo : ∀ (D:ℕ) (A B : D_ n),Wj A B ≤ D → vC A B from
  hgo (Wj M M') M M' le_rfl
 intro D;induction D using Nat.strong_induction_on with
 | h D ih =>
  intro A B hD;by_cases XH : ∀ ij : Fin n × Fin n,
   qE A (ij.1.1+1) (ij.2.1+1)=qE B (ij.1.1+1) (ij.2.1+1)
  · refine k7 hn _ A B (fun i hi j hj=>?_) le_rfl
    by_cases AZ : i=0∨i=n+1∨j=0∨j=n+1
    · exact jd A B hi hj AZ
    · simpa [show i - 1+1=i by omega,show j - 1+1=j by omega] using
        XH (⟨i-1,by omega⟩,⟨j-1,by omega⟩)
  · have wz : ∀ X Y : D_ n, (∃ ij : Fin n × Fin n,
          qE Y (ij.1.1+1) (ij.2.1+1) < qE X (ij.1.1+1) (ij.2.1+1)) →
        ∃ X' : D_ n,vC X X' ∧ Wj X' Y < Wj X Y:=by
      intro X Y ⟨ij₀,hij₀⟩
      let S:=u_ fun ij : Fin n × Fin n =>
        qE Y (ij.1.1+1) (ij.2.1+1) < qE X (ij.1.1+1) (ij.2.1+1)
      obtain ⟨ij,EL,E1⟩:=S.exists_max_image
        (fun pq=>qE X (pq.1.1+1) (pq.2.1+1))
        ⟨ij₀,(xz (hij₀))⟩
      have AJ : qE Y (ij.1.1+1) (ij.2.1+1) < qE X (ij.1.1+1) (ij.2.1+1):=(m_ EL).2
      have GJ : qE Y (ij.1.1+1) (ij.2.1+1)+2 ≤ qE X (ij.1.1+1) (ij.2.1+1):=by
        have pX:=jc X (ij.1.1+1) (ij.2.1+1);have pY:=jc Y (ij.1.1+1) (ij.2.1+1);omega
      have ZT : ∀ p ≤ n+1,∀ q ≤ n+1,
          (qE X p q-qE X (ij.1.1+1) (ij.2.1+1)).natAbs=1 →
          (qE Y p q-qE Y (ij.1.1+1) (ij.2.1+1)).natAbs=1 →
          qE X p q=qE X (ij.1.1+1) (ij.2.1+1) - 1:=by
        intro p hp q hq aX aY;by_contra Ys
        have Ey : qE X p q=qE X (ij.1.1+1) (ij.2.1+1)+1:=by omega
        have G2 : qE Y p q < qE X p q:=by omega
        by_cases AZ : p=0∨p=n+1∨q=0∨q=n+1
        · linarith [jd X Y hp hq AZ]
        · let pq : Fin n × Fin n:=(⟨p-1,by omega⟩,⟨q-1,by omega⟩)
          have e1 : pq.1.1+1=p:=by dsimp[pq];omega
          have e2 : pq.2.1+1=q:=by dsimp[pq];omega
          have hm:=E1 pq (n_ ⟨w_ _,by rwa [e1,e2]⟩);rw[e1,e2] at hm;omega
      have:=ij.1.2;have:=ij.2.2
      obtain ⟨X',Dz,DJ,D1⟩:=jh hn X ij
        (ZT _ (by omega) _ (by omega)
          (by rw[← Int.natAbs_neg,neg_sub];exact (xY X _ _).1)
          (by rw[← Int.natAbs_neg,neg_sub];exact (xY Y _ _).1))
        (ZT _ (by omega) _ (by omega) (xY X _ _).1 (xY Y _ _).1)
        (ZT _ (by omega) _ (by omega)
          (by rw[← Int.natAbs_neg,neg_sub];exact (zD X (by omega) (by omega)).1)
          (by rw[← Int.natAbs_neg,neg_sub];exact (zD Y (by omega) (by omega)).1))
        (ZT _ (by omega) _ (by omega)
          (zD X (by omega) (by omega)).1 (zD Y (by omega) (by omega)).1)
      refine ⟨X',Dz,sum_lt_sum (fun pq _=>?_) ⟨ij,w_ _,?_⟩⟩
      · by_cases he : pq=ij
        · subst he;rw[DJ];omega
        · rw[D1 _ (by have:=pq.1.2;omega) _ (by have:=pq.2.2;omega) fun e =>
            he (p_ (f_ (by have:=c_ fst e;dsimp at this;omega))
              (f_ (by have:=c_ snd e;dsimp at this;omega)))]
      · rw[DJ];omega
    have UH : ∃ ij : Fin n × Fin n,
        qE A (ij.1.1+1) (ij.2.1+1)≠qE B (ij.1.1+1) (ij.2.1+1):=by
      by_contra h;exact XH fun ij=>O_.mp fun g=>h ⟨ij,g⟩
    rcases UH with ⟨ij,Yy⟩;rcases lt_or_gt_of_ne Yy with AJ|Bg
    · have ZP : ∀ X Y,Wj X Y=Wj Y X:=fun X Y=>C_ fun pq _=>by rw[← Int.natAbs_neg,neg_sub]
      obtain ⟨B',Da,C5⟩:=wz B A ⟨ij,AJ⟩;exact jH (ih (Wj B' A) (by rw[ZP B A] at C5;omega) A B'
        (ZP A B').le) (jg hn Da)
    · obtain ⟨A',D3,C5⟩:=wz A B ⟨ij,Bg⟩
      exact jH D3 (ih (Wj A' B) (by omega) A' B le_rfl)
private lemma jj {n : ℕ} (hn : 2 ≤ n) (M : D_ n) :
 0 < S_ n M M := by
 have Q7 : 0 < Fintype.card (F_ n):=by
  rw[k4,sq];exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
 suffices UH : ∃ f : F_ n,R_ n f M.1=M.1 from
  div_pos (cast_pos.mpr (card_pos.mpr
   ⟨UH.choose,(xz (UH.choose_spec))⟩))
   (cast_pos.mpr Q7)
 let Y7 : F_ n:=inr (⟨0,by omega⟩,⟨0,by omega⟩)
 by_cases UB : ∀ u ∈ W_ n Y7,∃ v ∈ W_ n Y7,s(u,v) ∈ M.1
 · let c1 : qB n:=zz (u:=1) (v:=1) (d:=1) ⟨by omega,by omega,by omega,by omega⟩
   obtain ⟨v,hv,Cb⟩:=UB (qA c1) ((zP _ c1).mpr ⟨rfl,rfl⟩);set w:=(q9 n).symm v
   have Fz : qA w=v:=(q9 n).apply_symm_apply v
   rw[← Fz] at hv Cb;obtain ⟨wu,wv⟩:=(zP _ w).mp hv;dsimp only at wu wv
   have wp : qI c1 w:=(xP c1 w).mp (by
     rcases M.2.1 _ Cb with ⟨a,b,Ul,he⟩;rcases eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     exacts [Ul,(G_ n).adj_symm Ul])
   have Dt : w.1.2.2.1=0∨w.1.2.2.1=2:=by
     have:=w.1.2.2.2
     have Ax : c1.1.1.1=1∧c1.1.2.1.1=1∧c1.1.2.2.1=1:=⟨rfl,rfl,rfl⟩
     rcases wp with ⟨_,_,g|g⟩|⟨_,⟨g,_,_⟩|⟨_,g,_⟩⟩|⟨_,⟨_,_,g⟩|⟨_,g,_⟩⟩<;>omega
   have UT : ∀ ij : Fin n × Fin n,qA w ∈ W_ n (inl ij) → qA c1 ∉ W_ n (inl ij) →
       R_ n (inl ij) M.1=M.1:=fun ij hw hc=>if_neg fun Yw=>by
     obtain ⟨z,hz,BM⟩:=Yw _ hw;obtain ⟨e0,UV⟩:=card_eq_one.mp (M.2.2 (qA w))
     have DF : ∀ e',e' ∈ M.1∧qA w ∈ e' → e' = e0:=fun e' h=>by
       have:=(Finset.ext_iff.mp UV e').mp (n_ h)
       rwa [qp] at this
     rcases eq_iff.mp ((DF _ ⟨Cb,Sym2.mem_mk_right _ _⟩).trans
       (DF _ ⟨BM,mem_mk_left _ _⟩).symm) with ⟨e,_⟩ | ⟨rfl,_⟩
     · exact ((xP c1 w).mpr wp).1 e
     · exact hc hz
   rcases Dt with d0|d2
   · exact ⟨inl (⟨1,by omega⟩,⟨0,by omega⟩),UT _
       ((zH _ w).mpr (by dsimp;omega))
       (by rw[zH];dsimp[c1,zz];omega)⟩
   · exact ⟨inl (⟨0,by omega⟩,⟨0,by omega⟩),UT _
       ((zH _ w).mpr (by dsimp;omega))
       (by rw[zH];dsimp[c1,zz];omega)⟩
 · exact ⟨Y7,if_neg UB⟩
private lemma jk {n : ℕ} (hn : 2 ≤ n) (M : D_ n) : Tendsto
 (fun t : ℕ => dimerTVDist n (xm n t M) (fun _ => Y_ n))
 atTop (nhds 0) := by
 have : Nonempty (D_ n):=⟨M⟩
 have h:=zj (k2 (by omega)) (jj hn)
   (fun x y=>by simpa [jG] using ji (by omega) x y) M
 simpa only[xA,dimerTVDist,jG] using h
private noncomputable def xZ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
 (Wv : ∀ t : ℕ, t < m → Fin m → ℝ) (k : Fin m) : ℕ → ℝ
 | t =>
  if Uo : t < k.1 then
   have AV : t < m := t_ Uo k.2
   (M k ⟨t,AV⟩ - ∑ s : Fin t, have _ : s.1 < t:=s.2
    xZ M Wv k s.1*Wv s.1 (t_ s.2 AV) ⟨t,AV⟩) /
    Wv t AV ⟨t,AV⟩
  else if t=k.1 then 1 else 0
termination_by t => t
private noncomputable def zI {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ∀ k : ℕ, k < m → Fin m → ℝ
 | k, hk =>
  let YU : ∀ t : ℕ, t < m → Fin m → ℝ := fun t AV =>
   if _htk : t < k then zI M t AV else fun _ => 0
  let VF : ℕ → ℝ := xZ M YU ⟨k, hk⟩
  fun j =>
   if j.1 < k then 0
   else M ⟨k, hk⟩ j - ∑ t : Fin k, VF t.1 * YU t.1 (t_ t.2 hk) j
termination_by k => k
private noncomputable def qX {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
 fun i j => zI M i.1 i.2 j
private noncomputable def qZ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
 fun i j => xZ M (zI M) i j.1
private lemma jl {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
 (WI WK : ∀ t : ℕ, t < m → Fin m → ℝ) (k : Fin m)
 (hp : ∀ t (ht : t < k.1), WI t (t_ ht k.2) = WK t (t_ ht k.2)) :
 ∀ t : ℕ, xZ M WI k t = xZ M WK k t := by
 intro t;induction t using Nat.strong_induction_on with
 | h t ih =>
  rw[xZ,xZ];split_ifs with Uo
  · have AV : t < m:=t_ Uo k.2
    have Qq : (∑ s : Fin t,xZ M WI k s.1*WI s.1 (t_ s.2 AV) ⟨t,AV⟩) =
        ∑ s : Fin t,xZ M WK k s.1*WK s.1 (t_ s.2 AV) ⟨t,AV⟩:=by
      refine C_ fun s _=>?_
      rw[ih s.1 s.2,hp s.1 (t_ s.2 Uo)]
    dsimp only;rw[Qq,hp t Uo]
  · rfl
  · rfl
private lemma jm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {i j : Fin m} (Yy : j < i) : qZ M i j =
 (M i j - ∑ s : Fin j.1, qZ M i ⟨s.1, t_ s.2 j.2⟩ * qX M ⟨s.1, t_ s.2 j.2⟩ j) / qX M j j := by
 change xZ M (zI M) i j.1=_;have EU : j.1 < i.1:=Yy
 rw[xZ,dif_pos EU];rfl
private lemma jn {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
 qZ M i i = 1 := by
 change xZ M (zI M) i i.1=1;rw[xZ,dif_neg (Nat.lt_irrefl _),if_pos rfl]
private lemma jo {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {i j : Fin m} (Yy : i < j) :
 qZ M i j = 0 := by
 change xZ M (zI M) i j.1=0;have h1 : ¬ j.1 < i.1:=Nat.not_lt.mpr (le_of_lt Yy)
 have h2 : j.1≠i.1:=Nat.ne_of_gt Yy
 rw[xZ,dif_neg h1,if_neg h2]
private lemma jq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {i j : Fin m} (Yy : j < i) :
 qX M i j = 0 := by
 change zI M i.1 i.2 j=0;rw[zI];dsimp only;exact if_pos Yy
private lemma k8 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {i j : Fin m} (Yy : i ≤ j) : qX M i j =
 M i j - ∑ t : Fin i.1, qZ M i ⟨t.1, t_ t.2 i.2⟩ * qX M ⟨t.1, t_ t.2 i.2⟩ j := by
 change zI M i.1 i.2 j=_;rw[zI];dsimp only;rw[if_neg (Nat.not_lt.mpr Yy)];congr 1
 refine C_ fun t _=>?_
 have hL:=jl M
  (fun s DC=>if _htk : s < i.1 then zI M s DC else fun _=>0)
  (zI M) i (fun s hs=>dif_pos hs) t.1
 change xZ M _ i t.1*_=_;rw[hL,dif_pos t.2];rfl
private lemma jr {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (y0 : ∀ i : Fin m, qX M i i ≠ 0) :
 qZ M * qX M = M := by
 ext i j;simp only[mul_apply];have Qd : ∀ (k : Fin m) (f : Fin m → ℝ),
  (∑ s : Fin k.1,f ⟨s.1,t_ s.2 k.2⟩) = ∑ s ∈ u_ (fun s : Fin m=>s < k),f s:=by
  intro k f;refine sum_bij (fun (s : Fin k.1) _=>(⟨s.1,t_ s.2 k.2⟩ : Fin m))
   (fun s _=>(xz (s.2)))
   (fun a _ b _ h=>f_ (by simpa using xw h))
   (fun b hb=>⟨⟨b.1,(m_ hb).2⟩,w_ _,rfl⟩)
   (fun _ _=>rfl)
 by_cases Yy : i ≤ j
 · have UN : (∑ t : Fin m,qZ M i t*qX M t j)=qZ M i i*qX M i j +
         ∑ t ∈ u_ (fun t : Fin m=>t < i),qZ M i t*qX M t j:=by
     rw[← qi _ _ (w_ i)];congr 1;refine (sum_subset (fun t ht=>mem_erase.mpr
         ⟨ne_of_lt (m_ ht).2,w_ _⟩) ?_).symm
     intro t ht CA;have Bg : i < t:=lt_of_le_of_ne (not_lt.mp fun h =>
       CA ((xz h))) (mem_erase.mp ht).1.symm
     rw[jo M Bg,zero_mul]
   rw[UN,jn,one_mul,k8 M Yy,Qd i (fun t=>qZ M i t*qX M t j)];ring
 · have hji : j < i:=lt_of_not_ge Yy
   have UN : (∑ t : Fin m,qZ M i t*qX M t j)=qZ M i j*qX M j j +
         ∑ t ∈ u_ (fun t : Fin m=>t < j),qZ M i t*qX M t j:=by
     rw[← qi _ _ (w_ j)];congr 1;refine (sum_subset (fun t ht=>mem_erase.mpr
         ⟨ne_of_lt (m_ ht).2,w_ _⟩) ?_).symm
     intro t ht CA;have Bg : j < t:=lt_of_le_of_ne (not_lt.mp fun h =>
       CA ((xz h))) (mem_erase.mp ht).1.symm
     rw[jq M Bg,mul_zero]
   rw[UN,jm M hji,div_mul_cancel₀ _ (y0 j),Qd j (fun s=>qZ M i s*qX M s j)];ring
private lemma js {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
 {d cL cU aU bL η : ℝ} (hd : 0 < d) (DT : 0 ≤ aU) (_hbL : 0 ≤ bL)
 (hηa : η + aU < 1)
 (A0 : cU + bL * (d * aU) ≤ d * aU)
 (B5 : cL ≤ bL * (d * (1 - η - aU)))
 (Aq : bL * aU ≤ η)
 (yD : ∀ k : Fin m, d ≤ M k k)
 (Uc : ∀ k : Fin m, ∑ t ∈ u_ (fun t : Fin m => t < k), |M k t| ≤ cL)
 (Uw : ∀ k : Fin m, ∑ j ∈ u_ (fun j : Fin m => k < j), |M k j| ≤ cU) :
 (d * (1 - η)) ^ m ≤ M.det := by
 have h1mη : 0<1 - η:=by linarith
 have h1mηa : 0<1 - η - aU:=by linarith
 have yl : ∀ k:ℕ,∀ hk : k < m,
  let ik : Fin m:=⟨k,hk⟩
  (∑ t ∈ u_ (fun t : Fin m=>t < ik),|qZ M ik t| ≤ bL)∧d*(1 - η) ≤ qX M ik ik ∧
  (∑ j ∈ u_ (fun j : Fin m=>ik < j),|qX M ik j| ≤ d*aU):=by
  intro k;induction k using Nat.strong_induction_on with
  | h k ih =>
   intro hk;set ik : Fin m:=⟨k,hk⟩
   set Wd : xu m:=u_ (fun t : Fin m=>t < ik)
   set YM : xu m:=u_ (fun j : Fin m=>ik < j)
   have kW : ∀ (r : Fin m) (f : Fin m → ℝ), (∑ s : Fin r.1,f ⟨s.1,t_ s.2 r.2⟩) =
    ∑ s ∈ u_ (fun s : Fin m=>s < r),f s:=by
    intro r f;refine sum_bij (fun (s : Fin r.1) _=>(⟨s.1,t_ s.2 r.2⟩ : Fin m))
     (fun s _=>(xz (s.2)))
     (fun a _ b _ h=>f_ (by simpa using xw h))
     (fun b hb=>⟨⟨b.1,(m_ hb).2⟩,w_ _,rfl⟩)
     (fun _ _=>rfl)
   have kV : ∑ t ∈ Wd,|qZ M ik t| ≤ bL:=by
    have Uv : ∀ t ∈ Wd,d*(1 - η) * |qZ M ik t| ≤ |M ik t| +
     ∑ s ∈ u_ (fun s : Fin m=>s < t),
      |qZ M ik s| * |qX M s t|:=by
     intro t ht;have Uo : t.1 < k:=(m_ ht).2
     have Ev : d*(1 - η) ≤ qX M t t:=(ih t.1 Uo t.2).2.1
     have JH : 0 < qX M t t:=lt_of_lt_of_le (mul_pos hd h1mη) Ev
     have Yu : qZ M ik t*qX M t t=M ik t - ∑ s ∈ u_ (fun s : Fin m=>s < t),
      qZ M ik s*qX M s t:=by
      rw[jm M Uo,div_mul_cancel₀ _ JH.ne',kW t (fun s=>qZ M ik s*qX M s t)]
     calc d * (1 - η) * |qZ M ik t|
         ≤ qX M t t * |qZ M ik t|:=d_ Ev (N_ _)
       _ = |qZ M ik t * qX M t t| := by rw[abs_mul,abs_of_pos JH,mul_comm]
       _ ≤ |M ik t| + |∑ s ∈ u_ (fun s : Fin m => s < t), qZ M ik s * qX M s t| := by
           rw[Yu];exact (abs_sub _ _).trans (le_refl _)
       _ ≤ |M ik t| + ∑ s ∈ u_ (fun s : Fin m => s < t),
             |qZ M ik s| * |qX M s t|:=by
           gcongr;exact (qr _ _).trans
             (H_ (C_ fun _ _=>abs_mul _ _))
    have KM:=L_ Uv;rw[← mul_sum,qc] at KM
    have FG : (∑ t ∈ Wd,∑ s ∈ u_ (fun s : Fin m=>s < t),
     |qZ M ik s| * |qX M s t|) ≤
     (d*aU) * ∑ s ∈ Wd,|qZ M ik s|:=by
     have h2 : (∑ t ∈ Wd,∑ s ∈ u_ (fun s : Fin m=>s < t),
      |qZ M ik s| * |qX M s t|) =
      ∑ s ∈ Wd,|qZ M ik s| * ∑ t ∈ Wd.filter (fun t=>s < t),|qX M s t|:=by
      calc _ = ∑ t ∈ Wd,∑ s ∈ Wd, if s < t then |qZ M ik s| * |qX M s t| else 0:=by
            refine C_ fun t ht=>?_
            rw[← sum_filter];refine sum_congr ?_ fun _ _=>rfl
            ext s;simp only[mem_filter,Wd,mem_univ,true_and];have Uo : t < ik:=(m_ ht).2
            exact ⟨fun h=>⟨lt_trans h Uo,h⟩,fun h=>h.2⟩
        _ = ∑ s ∈ Wd,∑ t ∈ Wd, if s < t then |qZ M ik s| * |qX M s t| else 0:=sum_comm
        _ = _:=by
            refine C_ fun s _=>?_
            rw[← sum_filter,mul_sum]
     rw[h2,mul_sum];refine L_ fun s hs=>?_
     rw[mul_comm (d*aU)];refine mul_le_mul_of_nonneg_left ?_ (N_ _)
     have HH : s.1 < k:=(m_ hs).2
     refine (sum_le_sum_of_subset_of_nonneg
      (fun t ht=>n_ ⟨w_ _,(m_ ht).2⟩)
      (fun _ _ _=>N_ _)).trans (ih s.1 HH s.2).2.2
    have KL : d*(1 - η - aU)*(∑ t ∈ Wd,|qZ M ik t|) ≤ bL*(d*(1 - η - aU)):=by
     have:=Uc ik
     linarith
    have K6 : 0 < d*(1 - η - aU):=mul_pos hd h1mηa
    exact le_of_mul_le_mul_right (by linarith) K6
   have hDb : d*(1 - η) ≤ qX M ik ik:=by
    rw[k8 M (le_refl ik),kW ik (fun t=>qZ M ik t*qX M t ik)]
    have wr : |∑ t ∈ Wd,qZ M ik t*qX M t ik| ≤ bL*(d*aU):=by
     calc |∑ t ∈ Wd,qZ M ik t * qX M t ik|
         ≤ ∑ t ∈ Wd,|qZ M ik t| * |qX M t ik|:=(qr _ _).trans
             (H_ (C_ fun _ _=>abs_mul _ _))
       _ ≤ ∑ t ∈ Wd,|qZ M ik t| * (d * aU):=by
           refine L_ fun t ht=>mul_le_mul_of_nonneg_left ?_ (N_ _)
           have Uo : t.1 < k:=(m_ ht).2
           have Zd : ik ∈ u_ (fun j : Fin m=>t < j):=(xz Uo)
           exact (single_le_sum (fun _ _=>N_ _) Zd).trans
             (ih t.1 Uo t.2).2.2
       _ = (∑ t ∈ Wd,|qZ M ik t|) * (d * aU):=(sum_mul _ _ _).symm
       _ ≤ bL * (d * aU):=d_ kV (l_ hd.le DT)
    have h1 : -(bL*(d*aU)) ≤ -(∑ t ∈ Wd,qZ M ik t*qX M t ik) :=
     neg_le_neg ((le_abs_self _).trans wr)
    have AR : -(∑ t ∈ Wd,qZ M ik t*qX M t ik) ≥ -(d * η):=by
     have:=a_ Aq hd.le;linarith
    have h3 : d ≤ M ik ik:=yD ik
    have : d*(1 - η)=d-d * η:=by ring
    linarith
   have hUb : ∑ j ∈ YM,|qX M ik j| ≤ d*aU:=by
    have Uv : ∀ j ∈ YM,|qX M ik j| ≤ |M ik j| + ∑ t ∈ Wd,|qZ M ik t| * |qX M t j|:=by
     intro j hj;have CE : ik < j:=(m_ hj).2
     rw[k8 M (le_of_lt CE),kW ik (fun t=>qZ M ik t*qX M t j)]
     exact (abs_sub _ _).trans (add_le_add_right
      ((qr _ _).trans
       (H_ (C_ fun _ _=>abs_mul _ _))) _)
    calc ∑ j ∈ YM,|qX M ik j|
        ≤ ∑ j ∈ YM,|M ik j| + ∑ j ∈ YM,∑ t ∈ Wd,|qZ M ik t| * |qX M t j|:=by
          rw[← qc];exact L_ Uv
      _ ≤ cU + ∑ t ∈ Wd,|qZ M ik t| * ∑ j ∈ YM,|qX M t j| := by
          refine add_le_add (Uw ik) (H_ ?_)
          rw[sum_comm];exact C_ fun _ _=>(mul_sum _ _ _).symm
      _ ≤ cU + ∑ t ∈ Wd,|qZ M ik t| * (d * aU):=by
          refine add_le_add_right (L_ fun t ht=>mul_le_mul_of_nonneg_left ?_ (N_ _)) _
          have Uo : t.1 < k:=(m_ ht).2
          exact (sum_le_sum_of_subset_of_nonneg
            (fun j hj=>n_
              ⟨w_ _,lt_trans Uo (m_ hj).2⟩)
            (fun _ _ _=>N_ _)).trans (ih t.1 Uo t.2).2.2
      _ ≤ cU + bL * (d * aU):=by
          rw[← sum_mul];exact add_le_add_right
            (d_ kV (l_ hd.le DT)) _
      _ ≤ d * aU:=A0
   exact ⟨kV,hDb,hUb⟩
 obtain ⟨L,U,JV,HE,F8,GO,Go⟩ : ∃ L U : Matrix (Fin m) (Fin m) ℝ,
  M=L*U∧(∀ i j,i < j → L i j=0)∧(∀ i,L i i=1) ∧
  (∀ i j,j < i → U i j=0)∧(∀ i,d*(1 - η) ≤ U i i) :=
  ⟨qZ M,qX M,(jr M fun i=>(lt_of_lt_of_le (mul_pos hd h1mη) (yl i.1 i.2).2.1).ne').symm,
   fun _ _=>jo M,jn M,fun _ _=>jq M,fun i=>(yl i.1 i.2).2.1⟩
 clear yl;have FU : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ),
  (∀ i j : Fin k,j < i → A i j=0) → A.det = ∏ i : Fin k,A i i:=by
  intro k;induction k with
  | zero=>intro A _;rw[Matrix.det_fin_zero,Fin.prod_univ_zero]
  | succ k ih =>
   intro A hA;rw[Matrix.det_succ_column_zero,Fin.prod_univ_succ,
    sum_eq_single 0 (fun i _ hi=>by
     rw[hA i 0 (Fin.pos_iff_ne_zero.mpr hi),mul_zero,zero_mul])
     (fun h=>(h (w_ 0)).elim)]
   simp only[val_zero,pow_zero,one_mul,Fin.succAbove_zero];exact c_ (A 0 0 * ·)
    (ih _ fun i j Yy=>hA i.succ j.succ (Fin.succ_lt_succ_iff.mpr Yy))
 have D9 : L.det = ∏ i,L i i :=
  (Matrix.det_transpose L).symm.trans (FU L.transpose fun _ _=>HE _ _)
 rw[JV,det_mul,D9,FU U GO,prod_eq_one fun i _=>F8 i,one_mul]
 refine (H_ (by rw[prod_const,card_univ,qo])).trans
   (Finset.prod_le_prod₀ (fun _ _=>(mul_pos hd h1mη).le) fun i _=>Go i)
private lemma jt {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
 {d cL cU aU bL η : ℝ} (hd : 0 < d) (DT : 0 ≤ aU) (GM : 0 ≤ bL)
 (hηa : η + aU < 1)
 (A0 : cU + bL * (d * aU) ≤ d * aU)
 (B5 : cL ≤ bL * (d * (1 - η - aU)))
 (Aq : bL * aU ≤ η)
 (yD : ∀ k : Fin m, d ≤ M k k)
 (Uw : ∀ k : Fin m, ∑ j ∈ u_ (fun j : Fin m => k < j), |M k j| ≤ cL)
 (Uc : ∀ k : Fin m, ∑ t ∈ u_ (fun t : Fin m => t < k), |M k t| ≤ cU) :
 (d * (1 - η)) ^ m ≤ M.det := by
 let M' : Matrix (Fin m) (Fin m) ℝ:=fun i j=>M i.rev j.rev
 have VO : M'.det=M.det:=det_reindex_self Fin.revPerm M
 rw[← VO];refine js M' hd DT GM hηa A0 B5 Aq (fun k=>yD k.rev)
  (fun k=>?_) (fun k=>?_)
 · exact (sum_equiv Fin.revPerm (fun i=>by simp[Fin.rev_lt_rev])
     (fun _ _=>rfl)).trans_le (Uw k.rev)
 · exact (sum_equiv Fin.revPerm (fun i=>by simp[Fin.rev_lt_rev])
     (fun _ _=>rfl)).trans_le (Uc k.rev)
private noncomputable def xR : ℝ := (121 / 96 : ℝ) * (1 - 1437 / 100000)
private lemma ju {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (yD : ∀ k : Fin m, (121 / 96 : ℝ) ≤ M k k)
 (Uc : ∀ k : Fin m, ∑ t ∈ u_ (fun t : Fin m => t < k), |M k t| ≤ 317 / 1000)
 (Uw : ∀ k : Fin m, ∑ j ∈ u_ (fun j : Fin m => k < j), |M k j| ≤ 48 / 1000) :
 xR ^ m ≤ M.det :=
 js M (aU:=53 / 1000) (bL:=271 / 1000) (η := 1437 / 100000)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) yD Uc Uw
private lemma jv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (yD : ∀ k : Fin m, (121 / 96 : ℝ) ≤ M k k)
 (Uw : ∀ k : Fin m, ∑ j ∈ u_ (fun j : Fin m => k < j), |M k j| ≤ 317 / 1000)
 (Uc : ∀ k : Fin m, ∑ t ∈ u_ (fun t : Fin m => t < k), |M k t| ≤ 48 / 1000) :
 xR ^ m ≤ M.det :=
 jt M (aU:=53 / 1000) (bL:=271 / 1000) (η := 1437 / 100000)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) yD Uw Uc
private def jw (r : ℕ) (p q : Fin r) : ℤ :=
 let d : ℤ:=2 * (q.1 : ℤ) + 1 - 2 * (p.1 : ℤ)
 if (r : ℤ) ≤ d then d - 2 * (r : ℤ)
 else if d ≤ -(r : ℤ) then d + 2 * (r : ℤ)
 else d
private lemma vH (r : ℕ) (p q : Fin r) :
 jw r p q % (2 * (r : ℤ)) = (2 * (q.1 : ℤ) + 1 - 2 * (p.1 : ℤ)) % (2 * (r : ℤ)) := by
 dsimp only[jw];split_ifs
 · rw[Int.sub_emod_right]
 · rw[Int.add_emod_right]
 · rfl
private lemma vI {r : ℕ} (hr : Even r) (p q : Fin r) :
 |jw r p q| ≤ (r : ℤ) - 1 := by
 rcases hr with ⟨s,rfl⟩;dsimp only[jw];have hp:=p.2;have hq:=q.2;rw[abs_le];split_ifs<;>omega
private lemma vE {r : ℕ} (hr : 2 ≤ r) (p : Fin r) : jw r p p = 1 := by
 dsimp only[jw];split_ifs<;>omega
private lemma vF {r : ℕ} (_hr : 2 ≤ r) (p : Fin r) (hp : 0 < p.1) :
 jw r p ⟨p.1 - 1, by omega⟩ = -1 := by
 dsimp only[jw];have h1 : ((p.1 - 1:ℕ):ℤ)=(p.1:ℤ) - 1:=by omega
 simp only[h1];split_ifs<;>omega
private def zG {k r : ℕ} (f : Fin k → Option (Fin r)) : Prop :=
 ∀ Vz WA : Fin k,∀ q : Fin r,f Vz = some q → f WA = some q → Vz = WA
private lemma jx {r : ℕ} (W : Fin r → Fin r → ℝ)
 (hW : ∀ p q, 0 ≤ W p q) (G : xu r) {K : ℝ} (hK : 0 ≤ K)
 (Xo : ∀ p ∈ G, ∑ q : Fin r, W p q ≤ 7445 / 10000)
 (yD : ∀ p ∈ G, (25 / 96 : ℝ) * (69 / 50) ≤ W p p)
 (wr : ∀ p ∈ G, ∃ hp : 0 < p.1,
  (25 / 96 : ℝ) / (69 / 50) ≤ W p ⟨p.1 - 1, t_ (Nat.pred_lt hp.ne') p.2⟩)
 (Bp : ∀ p ∉ G, ∑ q : Fin r, W p q ≤ K) :
 ∑ f ∈ u_ (fun f : Fin r → Option (Fin r) => @ite _ (zG f) (J_ _) true false = true),
  (∏ p : Fin r, match f p with | none => (1 : ℝ) | some q => W p q) ≤
  (100 / 89 : ℝ) *
   (((100 / 89 : ℝ) * (1 + K)) ^ (r - G.card) * (1705 / 1000 : ℝ) ^ G.card) := by
 let wt:Bool → ℝ:=fun b=>if b then 89/100 else 1
 let Wr : Fin r → ℝ:=fun p=>if p ∈ G then 1705/1000 else (100/89:ℝ)*(1+K)
 let zW : ∀ (k:ℕ) (hk : k ≤ r),(Fin k → Option (Fin r)) → Bool
  | 0,_,_=>false
  | k+1,hk,f =>
   f ⟨k,lt_succ_self k⟩ == some ⟨k,Nat.lt_of_succ_le hk⟩
 let xS : Fin r → Option (Fin r) → ℝ:=fun p o =>
  match o with | none=>1 | some q=>W p q
 have VE : ∀ (k:ℕ) (hk : k ≤ r), ∑ f ∈ u_ (fun f : Fin k → Option (Fin r) =>
  @ite _ (zG f) (J_ _) true false=true),
  (∏ i : Fin k,xS ⟨i.1,v_ i.2 hk⟩ (f i))*wt (zW k hk f) ≤
  ∏ i : Fin k,Wr ⟨i.1,v_ i.2 hk⟩:=by
  intro k;induction k with
  | zero =>
   intro hk;have Qf : (u_ fun f : Fin 0 → Option (Fin r) =>
    @ite _ (zG f) (J_ _) true false=true) ⊆ univ :=
    filter_subset _ _
   refine (sum_le_sum_of_subset_of_nonneg Qf fun _ _ _=>by simp[wt]).trans ?_
   simp[wt]
  | succ k ih =>
   intro hk;let pk : Fin r:=⟨k,Nat.lt_of_succ_le hk⟩
   have wz : ∀ (g : Fin k → Option (Fin r)),zG g → (∑ o ∈ u_ (fun o : Option (Fin r) =>
    ∀ i : Fin k,∀ q : Fin r,o=some q → g i≠some q),
    xS pk o*wt (o == some pk)) ≤
    Wr pk*wt (zW k (le_of_succ_le hk) g):=by
    intro g _;set b:Bool:=zW k (le_of_succ_le hk) g
    let Wz : xu r:=u_ fun q : Fin r => ∀ i : Fin k,g i≠some q
    have yF : (∑ o ∈ u_ (fun o : Option (Fin r) =>
     ∀ i : Fin k,∀ q : Fin r,o=some q → g i≠some q),
     xS pk o*wt (o == some pk)) =
     1 + ∑ q ∈ Wz,W pk q*wt (q == pk):=by
     rw[sum_filter,Fintype.sum_option];simp[Wz,sum_filter,xS,wt]
    rw[yF];by_cases hG : pk ∈ G
    · simp only[Wr,hG,↓reduceIte]
      have hR:=Xo pk hG;have hD:=yD pk hG;obtain ⟨BX,hS⟩:=wr pk hG
      let W6 : Fin r:=⟨k-1,by omega⟩
      have Jj : W6≠pk:=fun h=>by
        have : k - 1=k:=xw h;have : 0 < k:=BX;omega
      have JL : ∀ S : xu r,Wz ⊆ S → ∑ q ∈ Wz,W pk q*wt (q == pk) ≤
            ∑ q ∈ S,W pk q - (11/100:ℝ)*(if pk ∈ S then W pk pk else 0):=by
        intro S CV;have Zb : ∑ q ∈ Wz,W pk q*wt (q == pk) ≤ ∑ q ∈ S,W pk q*wt (q == pk) :=
          sum_le_sum_of_subset_of_nonneg CV fun q _ _ =>
            l_ (hW pk q) (by dsimp[wt];split_ifs<;>norm_num)
        refine Zb.trans (H_ ?_)
        by_cases An : pk ∈ S
        · rw[if_pos An,← qi S (fun q=>W pk q*wt (q == pk)) An,
              ← qi S (fun q=>W pk q) An]
          have Fh : ∑ q ∈ S.erase pk,W pk q*wt (q == pk) = ∑ q ∈ S.erase pk,W pk q:=by
            refine C_ fun q hq=>?_
            have Ys : (q == pk)=false:=beq_false_of_ne (mem_erase.mp hq).1
            simp[wt,Ys]
          rw[Fh];simp only[beq_self_eq_true,wt,↓reduceIte];ring
        · rw[if_neg An,mul_zero,sub_zero]
          refine C_ fun q hq=>?_
          have Ys : (q == pk)=false:=beq_false_of_ne fun e=>An (e▸hq)
          simp[wt,Ys]
      cases hb : b with
      | false =>
          have h1:=JL univ (subset_univ _);have hR' : ∑ q : Fin r,W pk q≤7445/10000:=hR
          have hD' : (25/96:ℝ)*(69/50) ≤ W pk pk:=hD
          simp only[mem_univ,↓reduceIte,wt,qa] at h1 ⊢
          linarith
      | true =>
          have KX : W6 ∉ Wz:=by
            have Gi : 0 < k:=BX
            cases k with
            | zero=>omega
            | succ k' =>
                have GU : g ⟨k',lt_succ_self k'⟩ = some W6 :=
                  eq_of_beq (by simpa [b,zW,W6] using hb)
                intro ws;exact (m_ ws).2 ⟨k',lt_succ_self k'⟩ GU
          have Zj : Wz ⊆ univ.erase W6:=fun q hq=>mem_erase.mpr ⟨fun e=>KX (e▸hq),w_ q⟩
          have h1:=JL (univ.erase W6) Zj;have Z8 : pk ∈ univ.erase W6 :=
            mem_erase.mpr ⟨Jj.symm,w_ pk⟩
          have Zq : ∑ q ∈ univ.erase W6,W pk q = ∑ q : Fin r,W pk q-W pk W6:=by
            rw[← qi univ (W pk) (w_ W6)];ring
          rw[if_pos Z8,Zq] at h1;have hS' : (25/96:ℝ)/(69/50) ≤ W pk W6:=hS
          simp only[wt,↓reduceIte];linarith
    · simp only[Wr,hG,↓reduceIte]
      have hC:=Bp pk hG;have Zb : ∑ q ∈ Wz,W pk q*wt (q == pk) ≤ ∑ q : Fin r,W pk q:=by
        refine (L_ fun q _=>?_).trans
          (sum_le_univ_sum_of_nonneg fun q=>hW pk q)
        exact mul_le_of_le_one_right (hW pk q) (by dsimp[wt];split_ifs<;>norm_num)
      have Fg : (89/100:ℝ) ≤ wt b:=by dsimp[wt];split_ifs<;>norm_num
      have h1K : 0≤1+K:=by linarith
      calc 1 + ∑ q ∈ Wz,W pk q * wt (q == pk)
          ≤ 1+K:=by linarith
        _ = (100 / 89 : ℝ) * (1 + K) * (89 / 100):=by ring
        _ ≤ (100 / 89 : ℝ) * (1 + K) * wt b := a_ Fg (by positivity)
   let Wi:=u_ (fun g : Fin k → Option (Fin r) => @ite _ (zG g) (J_ _) true false=true)
   let Y3:=u_ (fun f : Fin (k+1) → Option (Fin r) => @ite _ (zG f) (J_ _) true false=true)
   have ZU : (∑ f ∈ Y3, (∏ i : Fin (k+1),xS ⟨i.1,v_ i.2 hk⟩ (f i))*wt (zW (k+1) hk f)) =
    ∑ g ∈ Wi,(∏ i : Fin k, xS ⟨i.1,v_ i.2 (le_of_succ_le hk)⟩ (g i)) *
     (∑ o ∈ u_ (fun o : Option (Fin r) =>
      ∀ i : Fin k,∀ q : Fin r,o=some q → g i≠some q),
      xS pk o*wt (o == some pk)):=by
    have Jf : (∑ g ∈ Wi,(∏ i : Fin k, xS ⟨i.1,v_ i.2 (le_of_succ_le hk)⟩ (g i)) *
     (∑ o ∈ u_ (fun o : Option (Fin r) =>
      ∀ i : Fin k,∀ q : Fin r,o=some q → g i≠some q),
      xS pk o*wt (o == some pk))) =
     ∑ x ∈ Wi.sigma (fun g=>u_ (fun o : Option (Fin r) =>
      ∀ i : Fin k,∀ q : Fin r,o=some q → g i≠some q)),
      (∏ i : Fin k, xS ⟨i.1,v_ i.2 (le_of_succ_le hk)⟩ (x.1 i)) *
       (xS pk x.2*wt (x.2 == some pk)):=by
     rw[sum_sigma];exact C_ fun _ _=>mul_sum _ _ _
    rw[Jf];refine sum_bij
     (fun f _=>⟨fun i : Fin k=>f i.castSucc,f (Fin.last k)⟩)
     (fun f hf=>by
      have Zt : zG f:=by
       have:=(m_ hf).2;split_ifs at this;assumption
      refine mem_sigma.mpr ⟨n_ ⟨w_ _,
       if_pos fun Vz WA q Vw Vx=>Fin.castSucc_inj.mp (Zt _ _ q Vw Vx)⟩,
       (xz (fun i q ho Gy=>?_))⟩
      exact (Fin.castSucc_lt_last i).ne (Zt i.castSucc (Fin.last k) q Gy ho))
     (fun Vu _ Vv _ Yu=>by
      have h1 : (fun i : Fin k=>Vu i.castSucc)=(fun i : Fin k=>Vv i.castSucc) :=
       c_ Sigma.fst Yu
      have h2 : Vu (Fin.last k)=Vv (Fin.last k):=by
       have:=(Sigma.mk.inj_iff.mp Yu).2;exact eq_of_heq this
      funext j
      refine Fin.lastCases h2 (fun i=>congrFun h1 i) j)
     (fun p hp=>by
      rcases p with ⟨g,o⟩;rcases mem_sigma.mp hp with ⟨hg,ho⟩;have Q6 : zG g:=by
       have:=(m_ hg).2;split_ifs at this;assumption
      have FK:=(m_ ho).2;let f : Fin (k+1) → Option (Fin r):=Fin.snoc g o
      refine ⟨f,(xz (if_pos ?_)),?_⟩
      · intro Vz WA q;dsimp only[f]
        refine Vz.lastCases ?_ (fun Vi=>?_)
        · refine WA.lastCases (fun _ _=>rfl) (fun Vj Vw Vx=>?_)
          rw[snoc_last] at Vw;rw[xc] at Vx;exact absurd Vx (FK Vj q Vw)
        · refine WA.lastCases (fun Vw Vx=>?_) (fun Vj Vw Vx=>?_)
          · rw[xc] at Vw;rw[snoc_last] at Vx
            exact absurd Vw (FK Vi q Vx)
          · rw[xc] at Vw;rw[xc] at Vx
            exact c_ Fin.castSucc (Q6 Vi Vj q Vw Vx)
      · have h1 : (fun i : Fin k=>f i.castSucc)=g:=funext fun i=>by simp only[f,xc]
        have h2 : f (Fin.last k)=o:=by simp only[f,snoc_last]
        exact Sigma.ext h1 (heq_of_eq h2))
     (fun f _=>by
      rw[Fin.prod_univ_castSucc,mul_assoc];rfl)
   rw[ZU,Fin.prod_univ_castSucc]
   calc _ ≤ ∑ g ∈ Wi, (∏ i : Fin k,xS ⟨i.1,v_ i.2 (le_of_succ_le hk)⟩ (g i)) *
             (Wr pk*wt (zW k (le_of_succ_le hk) g)):=by
         refine L_ fun g hg=>mul_le_mul_of_nonneg_left ?_ ?_
         · have Q6 : zG g:=by
             have:=(m_ hg).2;split_ifs at this;assumption
           exact wz g Q6
         · exact prod_nonneg fun i _=>by
             dsimp[xS];cases g i with | none=>norm_num | some q=>exact hW _ _
     _ = (∑ g ∈ Wi, (∏ i : Fin k,xS ⟨i.1,v_ i.2 (le_of_succ_le hk)⟩ (g i)) *
             wt (zW k (le_of_succ_le hk) g))*Wr pk:=by
         rw[sum_mul];exact C_ fun _ _=>by ring
     _ ≤ (∏ i : Fin k,Wr ⟨i.1,v_ i.2 (le_of_succ_le hk)⟩) * Wr pk := d_ (ih (le_of_succ_le hk))
           (by dsimp[Wr];split_ifs<;>positivity)
 have KT:=VE r (le_refl r);have hpE : (∏ i : Fin r,Wr i) =
  ((100/89:ℝ)*(1+K))^(r - G.card)*(1705/1000:ℝ) ^ G.card:=by
  simp only[Wr,prod_ite,filter_mem_eq_inter,univ_inter, prod_const]
  have AX:=xl (s:=univ) (p:=(· ∈ G));simp only[filter_mem_eq_inter,univ_inter,card_univ, qo] at AX
  rw[Nat.eq_sub_of_add_eq' AX,mul_comm]
 rw[← hpE]
 calc ∑ f ∈ u_ (fun f : Fin r → Option (Fin r) =>
         @ite _ (zG f) (J_ _) true false=true),
       (∏ p : Fin r,xS p (f p))
     ≤ (100/89:ℝ) * ∑ f ∈ u_ (fun f : Fin r → Option (Fin r) =>
         @ite _ (zG f) (J_ _) true false=true),
       (∏ p : Fin r,xS p (f p))*wt (zW r (le_refl r) f):=by
       rw[mul_sum];refine L_ fun f _=>?_
       have hp : 0 ≤ ∏ p : Fin r,xS p (f p):=prod_nonneg fun p _=>by
         dsimp[xS];cases f p with | none=>norm_num | some q=>exact hW _ _
       have hw : (89/100:ℝ) ≤ wt (zW r (le_refl r) f):=by
         dsimp[wt];split_ifs<;>norm_num
       nlinarith
   _ ≤ (100 / 89 : ℝ) * ∏ i : Fin r,Wr i := a_ KT (by norm_num)
private lemma jy {r : ℕ} (W : Fin r → Fin r → ℝ)
 (hW : ∀ p q, 0 ≤ W p q) (G : xu r) {K : ℝ} (hK : 0 ≤ K)
 (Xo : ∀ p ∈ G, ∑ q : Fin r, W p q ≤ 7445 / 10000)
 (yD : ∀ p ∈ G, (25 / 96 : ℝ) * (69 / 50) ≤ W p p)
 (wr : ∀ p ∈ G, ∃ hp : 0 < p.1,
  (25 / 96 : ℝ) / (69 / 50) ≤ W p ⟨p.1 - 1, t_ (Nat.pred_lt hp.ne') p.2⟩)
 (Bp : ∀ p ∉ G, ∑ q : Fin r, W p q ≤ K) :
 ∑ IJ ∈ (univ : Finset (Finset (Fin r) × Finset (Fin r))),
  (∑ e : ↥IJ.1 ≃ ↥IJ.2, ∏ p : ↥IJ.1, W p.1 (e p).1) ≤
  (100 / 89 : ℝ) *
   (((100 / 89 : ℝ) * (1 + K)) ^ (r - G.card) * (1705 / 1000 : ℝ) ^ G.card) := by
 let YZ:=u_ (fun f : Fin r → Option (Fin r) => @ite _ (zG f) (J_ _) true false=true)
 let yM : (Σ IJ : xu r × Finset (Fin r),↥IJ.1 ≃ ↥IJ.2) → Fin r → Option (Fin r) :=
  fun x p=>if hp : p ∈ x.1.1 then some (x.2 ⟨p,hp⟩).1 else none
 have Jf : (∑ IJ : xu r × Finset (Fin r), ∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,W p.1 (e p).1) =
  ∑ x : (Σ IJ : xu r × Finset (Fin r),↥IJ.1 ≃ ↥IJ.2), ∏ p : ↥x.1.1,W p.1 (x.2 p).1 :=
  (Fintype.sum_sigma (f:=fun x : (Σ IJ : xu r × Finset (Fin r),↥IJ.1 ≃ ↥IJ.2) =>
   ∏ p : ↥x.1.1,W p.1 (x.2 p).1)).symm
 rw[Jf];refine (le_trans ?_ (jx W hW G hK Xo yD wr Bp))
 have XZ : ∀ a b : (Σ IJ : xu r × Finset (Fin r),↥IJ.1 ≃ ↥IJ.2), yM a=yM b → a=b:=by
  rintro ⟨⟨V7,V9⟩,Vs⟩ ⟨⟨V8,Va⟩,Vt⟩ h;have hI : V7=V8:=by
   ext p;have hp:=congrFun h p;dsimp only[yM] at hp
   exact ⟨fun h1=>by_contra fun h2=>by simp only[h1,h2,↓reduceDIte,reduceCtorEq] at hp,
     fun h2=>by_contra fun h1=>by simp only[h1,h2,↓reduceDIte,reduceCtorEq] at hp⟩
  subst hI;have hJ : V9=Va:=by
   ext q;constructor<;>intro hq
   · obtain ⟨p,hp⟩:=Vs.surjective ⟨q,hq⟩
     have Bt:=congrFun h p.1;simp only[yM,p.2,↓reduceDIte,hp,Option.some.injEq] at Bt
     exact Bt▸(Vt p).2
   · obtain ⟨p,hp⟩:=Vt.surjective ⟨q,hq⟩
     have Bt:=congrFun h p.1;simp only[yM,p.2,↓reduceDIte,hp,Option.some.injEq] at Bt
     exact Bt.symm▸(Vs p).2
  subst hJ;refine Sigma.ext (p_ rfl rfl) (heq_of_eq (Equiv.ext fun p=>Subtype.ext ?_))
  have Bt:=congrFun h p.1;simpa only[yM,p.2,↓reduceDIte,Option.some.injEq] using Bt
 have ws : ∀ a,yM a ∈ YZ:=by
  rintro ⟨⟨I,J⟩,e⟩;refine (xz (if_pos fun Vz WA q Vw Vx=>?_))
  dsimp only[yM] at Vw Vx;split_ifs at Vw with hi₁;split_ifs at Vx with hi₂
  simp only[Option.some.injEq] at Vw Vx;exact c_ qy (e.injective (s_ (Vw.trans Vx.symm)))
 calc (∑ x : (Σ IJ : xu r × Finset (Fin r),↥IJ.1 ≃ ↥IJ.2), ∏ p : ↥x.1.1,W p.1 (x.2 p).1)
     = ∑ f ∈ univ.image yM, (∏ p : Fin r,match f p with | none=>(1:ℝ) | some q=>W p q):=by
       rw[sum_image fun a _ b _ h=>XZ a b h];refine C_ fun ⟨⟨I,J⟩,e⟩ _=>?_
       rw[← prod_filter_mul_prod_filter_not univ (· ∈ I)]
       have CG : ∏ p ∈ u_ (fun p : Fin r=>p ∉ I),
           (match yM ⟨(I,J),e⟩ p with | none=>(1:ℝ) | some q=>W p q)=1 :=
         prod_eq_one fun p hp=>by
           simp[yM,(m_ hp).2]
       rw[CG,mul_one];refine prod_bij (fun (p : ↥I) _=>p.1)
         (fun p _=>(xz (p.2)))
         (fun _ _ _ _ h=>s_ h)
         (fun p hp=>⟨⟨p,(m_ hp).2⟩,w_ _,rfl⟩)
         (fun p _=>by simp[yM,p.2])
   _ ≤ ∑ f ∈ YZ, (∏ p : Fin r,match f p with | none => (1 : ℝ) | some q => W p q) :=
       sum_le_sum_of_subset_of_nonneg
         (fun f hf=>by rcases i_ hf with ⟨a,_,rfl⟩;exact ws a)
         (fun f _ _=>prod_nonneg fun p _=>by
           cases f p with | none=>norm_num | some q=>exact hW _ _)
private lemma jz {r : ℕ} (hr : 2 ≤ r) (H : Matrix (Fin r) (Fin r) ℝ)
 (G : xu r) {K : ℝ} (hK : 0 ≤ K) (Vc : ℕ) (hL₀ : 2 * Vc ≤ 2 * r)
 (hrwP : ∀ p ∈ G, ∑ q : Fin r, |H p q| * (69 / 50 : ℝ) ^ jw r p q ≤ 7445 / 10000)
 (hrwN : ∀ p ∈ G, ∑ q : Fin r, |H p q| * (69 / 50 : ℝ) ^ (-jw r p q) ≤ 7445 / 10000)
 (yD : ∀ p ∈ G, (25 / 96 : ℝ) ≤ |H p p|)
 (wr : ∀ p ∈ G, ∃ hp : 0 < p.1, (25 / 96 : ℝ) ≤ |H p ⟨p.1 - 1, t_ (Nat.pred_lt hp.ne') p.2⟩|)
 (Bh : ∀ p ∈ G, p.1 + 1 < r)
 (hcrP : ∀ p ∉ G, ∑ q : Fin r, |H p q| * (69 / 50 : ℝ) ^ jw r p q ≤ K)
 (hcrN : ∀ p ∉ G, ∑ q : Fin r, |H p q| * (69 / 50 : ℝ) ^ (-jw r p q) ≤ K)
 (S : Finset (Finset (Fin r) × Finset (Fin r)))
 (hS : ∀ IJ ∈ S, IJ.1.card = IJ.2.card ∧ ∃ L' : ℕ, Vc ≤ L' ∧ Vc ≤ 2 * r - L' ∧ L' ≤ 2 * r ∧
  (L' : ℤ) % (2 * (r : ℤ)) =
   ((∑ q ∈ IJ.2, (2 * (q.1 : ℤ) + 1)) - ∑ p ∈ IJ.1, (2 * (p.1 : ℤ))) % (2 * (r : ℤ))) :
 ∑ IJ ∈ S, (if h : IJ.1.card = IJ.2.card then
  let Vr : ↥IJ.1 ≃ ↥IJ.2 := (xv h)
  |(H.submatrix (fun i : ↥IJ.1 => i.1) (fun j : ↥IJ.1 => (Vr j).1)).det|
  else 0) ≤
  2 * (100 / 89 : ℝ) * (69 / 50 : ℝ) ^ (-(Vc : ℤ)) *
   (((100 / 89 : ℝ) * (1 + K)) ^ (r - G.card) * (1705 / 1000 : ℝ) ^ G.card) := by
 let α : ℝ:=69/50
 have hα : 0 < α:=by norm_num
 have hα1 : 1 ≤ α:=by norm_num
 let Wp : Fin r → Fin r → ℝ:=fun p q => |H p q| * α ^ jw r p q
 let Wm : Fin r → Fin r → ℝ:=fun p q => |H p q| * α ^ (-jw r p q)
 have Uv : ∀ IJ ∈ S, (if h : IJ.1.card=IJ.2.card then
  let Vr : ↥IJ.1 ≃ ↥IJ.2:=(xv h)
  |(H.submatrix (fun i : ↥IJ.1=>i.1) (fun j : ↥IJ.1=>(Vr j).1)).det|
  else 0) ≤
  α ^ (-(Vc:ℤ))*((∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wp p.1 (e p).1) +
   (∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wm p.1 (e p).1)):=by
  intro IJ Ce;obtain ⟨y6,L',Gg,G6,C2,A1⟩:=hS IJ Ce;rw[dif_pos y6];set Vr : ↥IJ.1 ≃ ↥IJ.2:=(xv y6)
  dsimp only;rw[det_apply];simp only[Matrix.submatrix_apply];have VQ : |∑ σ : Perm ↥IJ.1,
   Perm.sign σ • ∏ p : ↥IJ.1,H (σ p).1 (Vr p).1| ≤
   ∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,|H p.1 (e p).1|:=by
   refine (qr _ _).trans (H_ ?_)
   refine sum_bij (fun (σ : Perm ↥IJ.1) _ => σ.symm.trans Vr)
    (fun _ _=>w_ _)
    (fun σ₁ _ σ₂ _ h=>Equiv.symm_bijective.injective
     (Equiv.ext fun p=>Vr.injective (Equiv.congr_fun h p)))
    (fun e _=>⟨(e.trans Vr.symm).symm,w_ _, Equiv.ext fun p=>by simp⟩)
    (fun σ _=>by
     have hs : |(((Perm.sign σ : ℤˣ):ℤ):ℝ)| = 1:=by
      rcases Int.units_eq_one_or (Perm.sign σ) with h|h<;>(rw[h];norm_num)
     rw[Units.smul_def,zsmul_eq_mul,abs_mul,hs,one_mul,abs_prod];rw[← prod_comp σ.symm]
     exact prod_congr rfl fun p _=>by
      dsimp only[trans_apply];rw[σ.apply_symm_apply])
  refine VQ.trans ?_
  rw[← qc,mul_sum];refine L_ fun e _=>?_
  set Wq:ℤ:=∑ p : ↥IJ.1,jw r p.1 (e p).1
  have J2 : Wq % (2*(r:ℤ))=(L' : ℤ) % (2*(r:ℤ)):=by
   have h1 : Wq % (2*(r:ℤ)) =
    (∑ p : ↥IJ.1,(2*((e p).1.1:ℤ)+1 - 2*(p.1.1:ℤ))) % (2*(r:ℤ)):=by
    rw[sum_int_mod,C_ fun p _=>vH r p.1 (e p).1, ← sum_int_mod]
   rw[h1,A1,qd];have hJ : (∑ p : ↥IJ.1,(2*((e p).1.1:ℤ)+1)) =
    ∑ q ∈ IJ.2,(2*(q.1:ℤ)+1):=by
    rw[← sum_attach IJ.2];exact sum_equiv e _ _ fun _=>rfl
   have hI : (∑ p : ↥IJ.1,(2*(p.1.1:ℤ))) = ∑ p ∈ IJ.1,(2*(p.1:ℤ)) :=
    sum_attach IJ.1 fun p=>2*(p.1:ℤ)
   rw[hJ,hI]
  have Gl : (Vc:ℤ) ≤ Wq∨(Vc:ℤ) ≤ -Wq:=by
   have hm : 0<2*(r:ℤ):=by omega
   have Qu : (Wq - (L' : ℤ)) % (2*(r:ℤ))=0:=by
    rw[Int.sub_emod,J2,sub_self,Int.zero_emod]
   obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero Qu;rcases lt_or_ge k 0 with Bn|Bn
   · have : 2*(r:ℤ)*k≤2*(r:ℤ)*(-1) :=
       mul_le_mul_of_nonneg_left (by omega) (by omega)
     exact B_ (by omega)
   · have : 0≤2*(r:ℤ)*k:=mul_nonneg (by omega) Bn
     exact A_ (by omega)
  have G4 : 0 ≤ ∏ p : ↥IJ.1,|H p.1 (e p).1|:=prod_nonneg fun _ _=>N_ _
  have DK : ∀ g : ↥IJ.1 → ℤ,(∏ p,α ^ g p) = α ^ ∑ p,g p:=fun g=>by
   induction (univ : Finset ↥IJ.1) using Finset.induction_on with
   | empty=>rw[Finset.prod_empty,sum_empty,zpow_zero]
   | insert a s ha ih=>rw[prod_insert ha,sum_insert ha,zpow_add₀ hα.ne',ih]
  simp only[Wp,Wm,prod_mul_distrib,DK,sum_neg_distrib]
  rw[show α ^ (-(Vc:ℤ))*((∏ p : ↥IJ.1,|H p.1 (e p).1|) * α ^ Wq +
   (∏ p : ↥IJ.1,|H p.1 (e p).1|) * α ^ (-Wq)) =
   (∏ p : ↥IJ.1,|H p.1 (e p).1|)*(α ^ (Wq + -(Vc:ℤ)) + α ^ (-Wq + -(Vc:ℤ))) by
   rw[zpow_add₀ hα.ne',zpow_add₀ hα.ne'];ring]
  refine le_mul_of_one_le_right G4 ?_
  rcases Gl with h|h
  · linarith [one_le_zpow₀ hα1 (show 0 ≤ Wq + -(Vc:ℤ) by omega), Z_ hα.le (-Wq + -(Vc:ℤ))]
  · linarith [one_le_zpow₀ hα1 (show 0 ≤ -Wq + -(Vc:ℤ) by omega), Z_ hα.le (Wq + -(Vc:ℤ))]
 have G0 : ∑ IJ : xu r × Finset (Fin r), (∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wp p.1 (e p).1) ≤
  (100/89:ℝ)*(((100/89:ℝ)*(1+K))^(r - G.card)*(1705/1000:ℝ) ^ G.card):=by
  refine jy Wp (fun p q=>l_ (N_ _) (Z_ hα.le _))
   G hK hrwP (fun p hp=>?_) (fun p hp=>?_) hcrP
  · dsimp only[Wp];rw[vE hr p,zpow_one]
    exact d_ (yD p hp) hα.le
  · obtain ⟨UC,hs⟩:=wr p hp
    refine ⟨UC,?_⟩
    dsimp only[Wp];rw[vF hr p UC,zpow_neg_one,div_eq_mul_inv];exact d_ hs (inv_nonneg.mpr hα.le)
 have GC : ∑ IJ : xu r × Finset (Fin r), (∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wm p.1 (e p).1) ≤
  (100/89:ℝ)*(((100/89:ℝ)*(1+K))^(r - G.card)*(1705/1000:ℝ) ^ G.card):=by
  let ec0 : Fin r ≃ Fin r :=
   { toFun:=fun q=>⟨(q.rev.1+r-1) % r,k_ _ (by omega)⟩
     invFun:=fun y=>(⟨(y.1+1) % r,k_ _ (by omega)⟩ : Fin r).rev
     left_inv:=fun q=>by
       apply Fin.rev_injective;rw[Fin.rev_rev];apply f_
       change (((q.rev.1+r-1) % r+1) % r)=q.rev.1;have ha : q.rev.1 < r:=q.rev.2
       by_cases h0 : q.rev.1=0
       · rw[h0,zero_add,o_ (show r-1 < r by omega), show r - 1+1=r by omega,mod_self]
       · have h1 : (q.rev.1+r-1) % r=q.rev.1 - 1:=by
           rw[show q.rev.1+r - 1=(q.rev.1-1)+r by omega,j_,
               o_ (show q.rev.1-1 < r by omega)]
         rw[h1,show q.rev.1 - 1+1=q.rev.1 by omega,o_ ha]
     right_inv:=fun y=>by
       apply Fin.ext;change ((⟨(y.1+1) % r,_⟩ : Fin r).rev.rev.1+r-1) % r=y.1
       rw[Fin.rev_rev];dsimp only;have:=y.2
       by_cases hl : y.1+1=r
       · simp[hl,o_ (show r-1 < r by omega)];omega
       · rw[o_ (show y.1+1 < r by omega), show y.1+1+r - 1=y.1+r by omega,j_,o_ y.2] }
  obtain ⟨ec,BK⟩ : ∃ ec : Fin r ≃ Fin r,∀ q : Fin r,(ec q).1=(q.rev.1+r-1) % r :=
   ⟨ec0,fun _=>rfl⟩
  let YK : Fin r → Fin r → ℝ:=fun p q=>Wm p.rev (ec q)
  let G' : xu r:=G.map ⟨Fin.rev,Fin.rev_injective⟩
  have Z0 : G'.card=G.card:=card_map _
  have Jn : (∑ IJ : xu r × Finset (Fin r), ∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wm p.1 (e p).1) =
   ∑ IJ : xu r × Finset (Fin r), ∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,YK p.1 (e p).1:=by
   let er : Fin r ≃ Fin r:=Fin.revPerm
   let JU : xu r × Finset (Fin r) ≃ Finset (Fin r) × Finset (Fin r) :=
    { toFun:=fun IJ=>(IJ.1.map er.toEmbedding,IJ.2.map ec.toEmbedding)
      invFun:=fun IJ=>(IJ.1.map er.symm.toEmbedding,IJ.2.map ec.symm.toEmbedding)
      left_inv:=fun ⟨I,J⟩ => by ext p<;>simp
      right_inv:=fun ⟨I,J⟩ => by ext p<;>simp }
   rw[← sum_comp JU];refine C_ fun ⟨I,J⟩ _=>?_
   let Wy : ∀ (A : xu r) (Z : Fin r ≃ Fin r),↥A ≃ ↥(A.map Z.toEmbedding) :=
    fun A Z=>⟨fun x=>⟨Z x.1,mem_map_of_mem _ x.2⟩,
     fun x=>⟨Z.symm x.1,by rcases mem_map.mp x.2 with ⟨a,ha,he⟩;simpa [← he]⟩,
     fun _=>by ext;simp,fun _=>by ext;simp⟩
   refine sum_equiv ⟨fun e=>((Wy I er).trans e).trans (Wy J ec).symm,
    fun e=>((Wy I er).symm.trans e).trans (Wy J ec),
    fun _=>Equiv.ext fun _=>by simp,fun _=>Equiv.ext fun _=>by simp⟩
    _ _ fun e=>Fintype.prod_equiv (Wy I er).symm _ _ fun p=>by
     have h1 : ((Wy I er).symm p).1.rev=p.1:=c_ qy ((Wy I er).apply_symm_apply p)
     have h2 : ec ((Wy J ec).symm (e p)).1=(e p).1 :=
      c_ qy ((Wy J ec).apply_symm_apply (e p))
     dsimp only[YK];exact congrArg₂ Wm h1.symm (by simp[h2])
  rw[Jn,← Z0];refine jy YK (fun p q=>l_ (N_ _) (Z_ hα.le _))
   G' hK (fun p hp=>?_) (fun p hp=>?_) (fun p hp=>?_) (fun p hp=>?_)
  · rcases mem_map.mp hp with ⟨a,ha,rfl⟩
    change ∑ q : Fin r,Wm a.rev.rev (ec q) ≤ _;rw[Fin.rev_rev,sum_comp ec];exact hrwN a ha
  · rcases mem_map.mp hp with ⟨a,ha,rfl⟩
    obtain ⟨Fx,hs⟩:=wr a ha;change _ ≤ |H a.rev.rev (ec a.rev)| * α ^ (-jw r a.rev.rev (ec a.rev))
    rw[Fin.rev_rev];have EV : ec a.rev=⟨a.1-1,by omega⟩:=by
      apply Fin.ext;rw[BK,Fin.rev_rev, show a.1+r - 1=(a.1-1)+r by omega,j_,
        o_ (by omega)]
    rw[EV,vF hr a Fx,neg_neg,zpow_one];exact d_ hs hα.le
  · rcases mem_map.mp hp with ⟨a,ha,rfl⟩
    have hal : a.1+1 < r:=Bh a ha
    have ZG : 0 < a.rev.1:=by rw[Fin.val_rev];omega
    refine ⟨ZG,?_⟩
    have EV : ec ⟨a.rev.1-1,t_ (Nat.pred_lt ZG.ne') a.rev.2⟩ = a:=by
      apply Fin.ext;rw[BK]
      have DI : (⟨a.rev.1-1,t_ (Nat.pred_lt ZG.ne') a.rev.2⟩ : Fin r).rev.1 =
          a.1+1:=by simp only[Fin.val_rev];omega
      rw[DI,show a.1+1+r - 1=a.1+r by omega,j_, o_ a.2]
    have F9 : YK a.rev ⟨a.rev.1-1,by omega⟩ = Wm a a:=by
      dsimp only[YK];rw[EV];congr 1;exact Fin.rev_rev a
    change _ ≤ YK a.rev ⟨a.rev.1-1,_⟩;rw[F9];dsimp only[Wm]
    rw[vE hr a,zpow_neg_one,div_eq_mul_inv];exact d_ (yD a ha) (inv_nonneg.mpr hα.le)
  · have Cn : p.rev ∉ G:=fun hg=>hp (by
      simpa [G',Fin.rev_rev] using mem_map_of_mem ⟨Fin.rev,Fin.rev_injective⟩ hg)
    dsimp only[YK];rw[sum_comp ec];exact hcrN p.rev Cn
 calc _ ≤ ∑ IJ ∈ S,α ^ (-(Vc : ℤ)) * ((∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wp p.1 (e p).1) +
          (∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wm p.1 (e p).1)):=L_ Uv
   _ = α ^ (-(Vc : ℤ)) * ((∑ IJ ∈ S,∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wp p.1 (e p).1) +
          (∑ IJ ∈ S,∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wm p.1 (e p).1)):=by
       rw[← mul_sum,qc]
   _ ≤ α ^ (-(Vc : ℤ)) * ((∑ IJ : xu r × Finset (Fin r),
             ∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wp p.1 (e p).1) +
          (∑ IJ : xu r × Finset (Fin r), ∑ e : ↥IJ.1 ≃ ↥IJ.2,∏ p : ↥IJ.1,Wm p.1 (e p).1)):=by
       refine a_ (add_le_add
         (sum_le_univ_sum_of_nonneg fun _=>sum_nonneg fun _ _ =>
           prod_nonneg fun _ _=>l_ (N_ _) (Z_ hα.le _))
         (sum_le_univ_sum_of_nonneg fun _=>sum_nonneg fun _ _ =>
           prod_nonneg fun _ _=>l_ (N_ _) (Z_ hα.le _)))
         (Z_ hα.le _)
   _ ≤ _:=by
       have Qm:=add_le_add G0 GC;have hz : 0 ≤ α ^ (-(Vc:ℤ)):=Z_ hα.le _
       have:=a_ Qm hz
       dsimp only[α] at this;linarith
private abbrev Q_ {n : ℕ} (c : qB n) : ℕ := (c.1.1.1 + c.1.2.1.1 + c.1.2.2.1) % 2
private abbrev qR (n : ℕ) : Type := {c : qB n // Q_ c = 0}
private abbrev xC (n : ℕ) : Type := {c : qB n // Q_ c = 1}
private lemma zA {n : ℕ} {a b : qB n} (h : qI a b) :
 Q_ a + Q_ b = 1 := by
 dsimp only[Q_];rcases h with ⟨hu,hv,hd|hd⟩|⟨hv,⟨h1,h2,hu⟩|⟨h1,h2,hu⟩⟩ |
  ⟨hu,⟨h1,h2,hv⟩ | ⟨h1,h2,hv⟩⟩
 · have:=a.1.2.2.2;have:=b.1.2.2.2;rw[hu,hv];omega
 · have:=a.1.2.2.2;have:=b.1.2.2.2;rw[hu,hv];omega
 · rw[hv,h1,h2,hu];omega
 · rw[hv,h1,h2,hu];omega
 · rw[hu,h1,h2,hv];omega
 · rw[hu,h1,h2,hv];omega
private lemma zM {n : ℕ} {a b : qB n} (h : qI a b) :
 qI b a := by
 rw[← xP] at h ⊢;exact zn h
private def qF {n : ℕ} (a b : qB n) : ℝ := if a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧
 ((a.1.2.2.1=0∧b.1.2.2.1=3)∨(a.1.2.2.1=3∧b.1.2.2.1=0)) then -1
 else if qI a b then 1
 else 0
private lemma jX {n : ℕ} (a b : qB n) : qF a b = qF b a := by
 dsimp only[qF];by_cases h1 : a.1.1=b.1.1∧a.1.2.1=b.1.2.1 ∧
  ((a.1.2.2.1=0∧b.1.2.2.1=3)∨(a.1.2.2.1=3∧b.1.2.2.1=0))
 · rw[if_pos h1,if_pos ⟨h1.1.symm,h1.2.1.symm,h1.2.2.elim (fun g=>B_ ⟨g.2,
   g.1⟩) (fun g=>A_ ⟨g.2,g.1⟩)⟩]
 · have AR : ¬(b.1.1=a.1.1∧b.1.2.1=a.1.2.1 ∧
       ((b.1.2.2.1=0∧a.1.2.2.1=3)∨(b.1.2.2.1=3∧a.1.2.2.1=0))) :=
     fun h=>h1 ⟨h.1.symm,h.2.1.symm,h.2.2.elim (fun g=>B_ ⟨g.2,g.1⟩) (fun g=>A_ ⟨g.2,g.1⟩)⟩
   rw[if_neg h1,if_neg AR];by_cases h2 : qI a b
   · rw[if_pos h2,if_pos (zM h2)]
   · rw[if_neg h2,if_neg fun h=>h2 (zM h)]
private lemma jP {n : ℕ} (a b : qB n) :
 qF a b ≠ 0 ↔ qI a b := by
 dsimp only[qF];split_ifs with h1 h2
 · simp only[ne_eq,show (-1:ℝ)≠0 by norm_num,not_false_eq_true,true_iff]
   refine A_ ⟨h1.1,h1.2.1,?_⟩
   rcases h1.2.2 with ⟨g1,g2⟩|⟨g1,g2⟩<;>omega
 · simp[h2]
 · simp[h2]
private lemma z9 {n : ℕ} {a b : qB n} (h : qI a b) :
 qF a b = 1 ∨ qF a b = -1 := by
 dsimp only[qF];split_ifs with h1
 · exact B_ rfl
 · exact A_ rfl
private lemma x5 {n : ℕ} (M : D_ n) (c : qB n) :
 ∃! c' : qB n, qI c c' ∧ s(qA c, qA c') ∈ M.1 := by
 obtain ⟨e,he⟩:=card_eq_one.mp (M.2.2 (qA c));have B3 : e ∈ M.1∧qA c ∈ e:=by
  have : e ∈ ({e' ∈ M.1 | qA c ∈ e'}):=he▸mem_singleton_self e
  exact m_ this
 obtain ⟨u,v,UJ,rfl⟩:=M.2.1 e B3.1;have ws : qA c=u∨qA c=v:=mem_iff.mp B3.2
 have Yr : ∀ w : V_ n,(G_ n).Adj (qA c) w → s(qA c,w) ∈ M.1 →
  ∃! c' : qB n,qI c c' ∧ s(qA c,qA c') ∈ M.1:=by
  intro w wp DE;refine ⟨x9 w,?_,fun c' CH=>?_⟩
  · have Uj : qA (x9 w)=w:=(q9 n).right_inv w
    exact ⟨(xP _ _).mp (Uj.symm▸wp),Uj.symm▸DE⟩
  · have hmem' : s(qA c,qA c') ∈ ({e' ∈ M.1 | qA c ∈ e'}):=n_ ⟨CH.2,mem_mk_left _ _⟩
    have Cw : s(qA c,w) ∈ ({e' ∈ M.1 | qA c ∈ e'}):=n_ ⟨DE,mem_mk_left _ _⟩
    rw[he,qp] at hmem' Cw;have Fw : s(qA c,qA c')=s(qA c,w):=hmem'.trans Cw.symm
    rcases eq_iff.mp Fw with ⟨_,Uj⟩|⟨h1,_⟩
    · exact (q9 n).injective (Uj.trans ((q9 n).right_inv w).symm)
    · exact absurd (h1.symm▸wp) ((G_ n).loopless.irrefl _)
 rcases ws with rfl|rfl
 · exact Yr v UJ B3.1
 · exact Yr u ((G_ n).adj_symm UJ) (by rw[xg];exact B3.1)
private noncomputable def qH {n : ℕ} (M : D_ n) : qR n ≃ xC n where
 toFun b :=
  let c':=r_ (x5 M b.1);have CH:=(E_ (x5 M b.1)).1.1
  ⟨c',by have h1:=zA CH;rw[b.2,zero_add] at h1;exact h1⟩
 invFun w :=
  let c':=r_ (x5 M w.1);have CH:=(E_ (x5 M w.1)).1.1
  ⟨c',by
   have h1:=zA CH;rw[w.2] at h1;exact Nat.add_left_cancel (h1.trans (add_zero 1).symm)⟩
 left_inv b:=by
  apply s_;set w1:=r_ (x5 M b.1);have Cr:=(E_ (x5 M b.1)).1;exact ((E_ (x5 M w1)).2 b.1
   ⟨zM Cr.1,by rw[xg];exact Cr.2⟩).symm
 right_inv w:=by
  apply s_;set b1:=r_ (x5 M w.1);have AE:=(E_ (x5 M w.1)).1;exact ((E_ (x5 M b1)).2 w.1
   ⟨zM AE.1,by rw[xg];exact AE.2⟩).symm
private lemma zB {n : ℕ} (M : D_ n) (b : qR n) : qI b.1 (qH M b).1 ∧
 s(qA b.1, qA (qH M b).1) ∈ M.1 :=
 (E_ (x5 M b.1)).1
private lemma xQ {n : ℕ} (M : D_ n) (b : qR n) (w : xC n) :
 qH M b = w ↔ s(qA b.1, qA w.1) ∈ M.1 := by
 refine ⟨fun h=>h▸(zB M b).2,fun hm=>Subtype.ext ?_⟩
 obtain ⟨u,v,UJ,Yu⟩:=M.2.1 _ hm;have wp : qI b.1 w.1:=by
  rw[← xP];rcases eq_iff.mp Yu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact UJ
  · exact (G_ n).adj_symm UJ
 exact ((E_ (x5 M b.1)).2 w.1 ⟨wp,hm⟩).symm
private lemma ka (n : ℕ) {Ve Vf : D_ n}
 (h : ∀ b : qR n, qH Ve b = qH Vf b) : Ve = Vf := by
 have wr : ∀ A B : D_ n, (∀ b : qR n,qH A b=qH B b) → A.1 ⊆ B.1:=by
  intro A B Ul e he;obtain ⟨u,v,UJ,rfl⟩:=A.2.1 e he;set cu:=x9 u;set cv:=x9 v
  have BT : qA cu=u:=(q9 n).right_inv u
  have BQ : qA cv=v:=(q9 n).right_inv v
  have wp : qI cu cv:=(xP cu cv).mp (by rwa [BT,BQ])
  have yB:=zA wp;by_cases hp : Q_ cu=0
  · let b : qR n:=⟨cu,hp⟩
    let w : xC n:=⟨cv,by omega⟩
    have Yu : qH B b=w:=(Ul b).symm.trans ((xQ A b w).mpr (by rwa [BT,BQ]))
    have:=(xQ B b w).mp Yu
    rwa [BT,BQ] at this
  · let b : qR n:=⟨cv,by omega⟩
    let w : xC n:=⟨cu,by omega⟩
    have Yu : qH B b=w:=(Ul b).symm.trans ((xQ A b w).mpr
        (by rw[BT,BQ,xg];exact he))
    have:=(xQ B b w).mp Yu
    rwa [BT,BQ,xg] at this
 exact s_ (Finset.Subset.antisymm (wr Ve Vf h) (wr Vf Ve fun b=>(h b).symm))
private noncomputable def kA (n : ℕ) (e : qR n ≃ xC n) (wp : ∀ b : qR n, qI b.1 (e b).1) : D_ n :=
 let M : xr n := univ.image fun b : qR n => s(qA b.1,qA (e b).1)
 ⟨M,by
  refine ⟨fun ed Fe => ?_,fun v => ?_⟩
  · rcases i_ Fe with ⟨b,_,rfl⟩
    exact ⟨_,_,(xP _ _).mpr (wp b),rfl⟩
  · set c:=x9 v
    have hc : qA c = v:=(q9 n).right_inv v
    have CR : Q_ c = 0 ∨ Q_ c = 1:=by dsimp[Q_];omega
    rcases CR with UC|AY
    · let Vk : qR n:=⟨c,UC⟩
      refine card_eq_one.mpr ⟨s(qA Vk.1,qA (e Vk).1),?_⟩
      ext ed;simp only[mem_filter,qp,M,mem_image, mem_univ,true_and];refine ⟨?_,fun h=>by
        rw[h];exact ⟨⟨Vk,rfl⟩,by simp[Vk,hc]⟩⟩
      rintro ⟨⟨b,rfl⟩,ws⟩;rcases mem_iff.mp ws with h1|h2
      · have hb : b=Vk:=s_ ((q9 n).injective (h1.symm.trans hc.symm))
        rw[hb]
      · have BE : c=(e b).1:=(q9 n).injective (hc.trans h2)
        have:=(e b).2;rw[← BE,UC] at this;omega
    · let WV : xC n:=⟨c,AY⟩
      let Vk : qR n:=e.symm WV
      refine card_eq_one.mpr ⟨s(qA Vk.1,qA (e Vk).1),?_⟩
      ext ed;simp only[mem_filter,qp,M,mem_image, mem_univ,true_and];refine ⟨?_,fun h=>by
        rw[h];exact ⟨⟨Vk,rfl⟩,by rw[show (e Vk).1=c from c_ qy
          (e.apply_symm_apply WV),hc];exact Sym2.mem_mk_right _ _⟩⟩
      rintro ⟨⟨b,rfl⟩,ws⟩;rcases mem_iff.mp ws with h1|h2
      · have Br : c=b.1:=(q9 n).injective (hc.trans h1)
        have:=b.2;rw[← Br,AY] at this;omega
      · have BE : e b=WV:=s_ ((q9 n).injective (h2.symm.trans hc.symm))
        have hb : b=Vk:=e.injective (by simpa [Vk] using BE)
        rw[hb]⟩
private lemma jO (n : ℕ) (e : qR n ≃ xC n) (wp : ∀ b : qR n, qI b.1 (e b).1) (b : qR n) :
 qH (kA n e wp) b = e b :=
 (xQ _ b (e b)).mpr (X_ _ (w_ b))
private noncomputable def xO (n : ℕ) (Vr : qR n ≃ xC n) (M : D_ n) : ℝ :=
 (((Perm.sign ((qH M).trans Vr.symm) : ℤˣ) : ℤ) : ℝ) * ∏ b : qR n,qF b.1 (qH M b).1
private lemma kc (n : ℕ) (Vr : qR n ≃ xC n) (M : D_ n) :
 xO n Vr M = 1 ∨ xO n Vr M = -1 := by
 have ZW : ∀ {x y : ℝ},(x=1∨x = -1) → (y=1∨y = -1) → (x*y=1∨x*y = -1):=by
  rintro x y (rfl | rfl) (rfl | rfl)<;>norm_num
 dsimp only[xO];refine ZW ?_ ?_
 · rcases Int.units_eq_one_or (Perm.sign ((qH M).trans Vr.symm)) with h|h<;>simp[h]
 · have : ∀ S : Finset (qR n), (∏ b ∈ S,qF b.1 (qH M b).1)=1 ∨
         (∏ b ∈ S,qF b.1 (qH M b).1) = -1:=by
     intro S;induction S using Finset.induction_on with
     | empty=>exact A_ rfl
     | insert a s ha ih =>
         rw[prod_insert ha];exact ZW (z9 (zB M a).1) ih
   exact this univ
private lemma kd {n m : ℕ} (hm : 2 ≤ m) (Dn : Even m) (Vr : qR n ≃ xC n) (M M' : D_ n)
 (b : Fin m → qR n) (yG : Injective b)
 (w : Fin m → xC n)
 (A2 : ∀ t : Fin m, qH M (b t) = w t)
 (Ac : ∀ t : Fin m, qH M' (b t) = w ⟨(t.1 + 1) % m, k_ _ (by omega)⟩)
 (DA : ∀ x : qR n, (∀ t : Fin m, x ≠ b t) → qH M' x = qH M x)
 (AK : (∏ t : Fin m, qF (b t).1 (w t).1 *
  qF (b t).1 (w ⟨(t.1 + 1) % m, k_ _ (by omega)⟩).1) = -1) :
 xO n Vr M' = xO n Vr M := by
 have XV : ∀ (k:ℕ) (hk : k < m), ∃ τ : Perm (qR n), Perm.sign τ = (-1 : ℤˣ) ^ k ∧
  (∀ j:ℕ,(hj : j < k) → τ (b ⟨j,by omega⟩)=b ⟨j+1,by omega⟩) ∧
  τ (b ⟨k,hk⟩)=b ⟨0,by omega⟩ ∧
  (∀ x : qR n,(∀ j:ℕ,(hj : j ≤ k) → x≠b ⟨j,by omega⟩) → τ x=x):=by
  intro k;induction k with
  | zero =>
   intro hk;exact ⟨1,by simp,fun j hj=>by omega,rfl,fun _ _=>rfl⟩
  | succ k ih =>
   intro hk;obtain ⟨τ₀,Yt,AJ,AI,Cd⟩:=ih (by omega);let bk : qR n:=b ⟨k,by omega⟩
   let YC : qR n:=b ⟨k+1,hk⟩
   have Ys : bk≠YC:=fun h=>by have:=xw (yG h);dsimp at this;omega
   refine ⟨τ₀ * Equiv.swap bk YC,?_,?_,?_,?_⟩
   · rw[map_mul,Yt,Perm.sign_swap Ys,pow_succ]
   · intro j hj
     simp only[Perm.mul_apply];by_cases GY : j < k
     · have h1 : b ⟨j,by omega⟩ ≠ bk:=fun h=>by
         have:=xw (yG h);dsimp at this;omega
       have h2 : b ⟨j,by omega⟩ ≠ YC:=fun h=>by
         have:=xw (yG h);dsimp at this;omega
       rw[swap_apply_of_ne_of_ne h1 h2,AJ j GY]
     · have BH : j=k:=by omega
       subst BH;change τ₀ (Equiv.swap bk YC bk)=YC;rw[swap_apply_left]
       exact Cd YC fun j' hj' h=>by
         have:=xw (yG h);dsimp at this;omega
   · simp only[Perm.mul_apply]
     change τ₀ (Equiv.swap bk YC YC)=b ⟨0,by omega⟩;rw[swap_apply_right];exact AI
   · intro x hx
     simp only[Perm.mul_apply]
     rw[swap_apply_of_ne_of_ne (hx k (by omega)) (hx (k+1) (le_refl _))]
     exact Cd x fun j hj=>hx j (by omega)
 obtain ⟨τ,hτsgn,hτlt,hτlast,hτfix⟩:=XV (m-1) (by omega);have hτ_neg : Perm.sign τ = -1:=by
   rw[hτsgn];rcases Dn with ⟨s,rfl⟩;have hs : 1 ≤ s:=by omega
   rw[show s+s - 1=2*(s-1)+1 by omega,pow_add,pow_mul,pow_one];simp
 have Xn : (qH M').trans Vr.symm = τ.trans ((qH M).trans Vr.symm):=by
  apply Equiv.ext;intro x;simp only[trans_apply];apply c_ Vr.symm
  by_cases hx : ∃ t : Fin m,x=b t
  · rcases hx with ⟨t,rfl⟩
    rw[Ac t];by_cases EW : t.1 < m - 1
    · rw[hτlt t.1 EW,A2 ⟨t.1+1,by omega⟩]
      exact c_ w (f_ (o_ (by omega)))
    · have Dg : t=⟨m-1,by omega⟩:=f_ (by have:=t.2;dsimp;omega)
      rw[Dg,hτlast,A2 ⟨0,by omega⟩]
      exact c_ w (f_ (by dsimp;rw[show m - 1+1=m by omega,mod_self]))
  · simp only[not_exists] at hx
    rw[hτfix x fun j hj=>hx ⟨j,by omega⟩,DA x hx]
 have XW : (((Perm.sign ((qH M').trans Vr.symm) : ℤˣ):ℤ):ℝ) =
  -(((Perm.sign ((qH M).trans Vr.symm) : ℤˣ):ℤ):ℝ):=by
  have Z2 : τ.trans ((qH M).trans Vr.symm)=((qH M).trans Vr.symm) * τ:=rfl
  rw[Xn,Z2,map_mul,hτ_neg];simp
 let Wn : Finset (qR n):=univ.image b
 have Ql : (∏ x : qR n,qF x.1 (qH M' x).1) = -(∏ x : qR n,qF x.1 (qH M x).1):=by
  rw[← prod_filter_mul_prod_filter_not univ (· ∈ Wn),
   ← prod_filter_mul_prod_filter_not univ (· ∈ Wn)]
  have KA : (∏ x ∈ u_ (fun x=>x ∉ Wn), qF x.1 (qH M' x).1) = ∏ x ∈ u_ (fun x=>x ∉ Wn),
   qF x.1 (qH M x).1:=by
   refine prod_congr rfl fun x hx=>?_
   have yf : ∀ t : Fin m,x≠b t:=fun t ht=>(m_ hx).2 (ht▸X_ b (w_ t))
   rw[DA x yf]
  have QZ : Finset.filter (· ∈ Wn) univ=Wn:=by ext x;simp
  rw[KA,QZ,prod_image fun _ _ _ _ h=>yG h, prod_image fun _ _ _ _ h=>yG h]
  set pM:ℝ:=∏ t : Fin m,qF (b t).1 (qH M (b t)).1
  set YT:ℝ:=∏ t : Fin m,qF (b t).1 (qH M' (b t)).1
  have Xh : pM*YT = -1:=by
   rw[← prod_mul_distrib,← AK];exact prod_congr rfl fun t _=>by rw[A2 t,Ac t]
  have Ju : pM*pM=1:=by
   rw[← prod_mul_distrib];refine prod_eq_one fun t _=>?_
   rcases z9 (zB M (b t)).1 with h|h<;>rw[h]<;>norm_num
  have EB : YT = -pM:=by
   calc YT = (pM * pM) * YT:=by rw[Ju,one_mul]
     _ = pM * (pM * YT):=mul_assoc _ _ _
     _ = -pM:=by rw[Xh];ring
  rw[EB];ring
 dsimp only[xO];rw[XW,Ql];ring
private lemma ke {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (U9 : Even m)
 (Vr : qR n ≃ xC n) (f : F_ n) (M : D_ n)
 (UB : ∀ u ∈ W_ n f, ∃ v ∈ W_ n f, s(u, v) ∈ M.1)
 (c : Fin (2 * m) → qB n) (Am : Injective c)
 (Uf : ∀ k : Fin (2 * m), qI (c k) (c ⟨(k.1 + 1) % (2 * m), k_ _ (by omega)⟩))
 (B8 : ∀ k l : Fin (2 * m), qI (c k) (c l) →
  l.1 = (k.1 + 1) % (2 * m) ∨ k.1 = (l.1 + 1) % (2 * m))
 (ws : ∀ x : qB n, qA x ∈ W_ n f ↔ ∃ k, x = c k)
 (AK : (∏ k : Fin (2 * m), qF (c k) (c ⟨(k.1 + 1) % (2 * m), k_ _ (by omega)⟩)) = -1) :
 xO n Vr ⟨R_ n f M.1, zU hn f M⟩ = xO n Vr M := by
 have wo : 0<2*m:=by omega
 set M' : D_ n:=⟨R_ n f M.1,zU hn f M⟩
 have BP : M'.1=symmDiff M.1 (faceEdges n f):=if_pos UB
 have Zy : ∀ (g : Fin (2*m) → qB n), Injective g →
  (∀ k : Fin (2*m),qI (g k) (g ⟨(k.1+1) % (2*m),k_ _ wo⟩)) →
  (∀ x : qB n,qA x ∈ W_ n f ↔ ∃ k,x=g k) →
  (∏ k : Fin (2*m),qF (g k) (g ⟨(k.1+1) % (2*m),k_ _ wo⟩)) = -1 → (∀ t : Fin m,
   s(qA (g ⟨2*t.1,by omega⟩), qA (g ⟨2*t.1+1,by omega⟩)) ∈ M.1 ∧
   s(qA (g ⟨2*t.1+1,by omega⟩), qA (g ⟨(2*t.1+2) % (2*m),k_ _ wo⟩)) ∉ M.1) →
  Q_ (g ⟨0,wo⟩)=0 → xO n Vr M' = xO n Vr M:=by
  intro g Q6 BG A6 Bi B0 G3;have yB : ∀ k : Fin (2*m),Q_ (g k)=k.1 % 2:=by
   rintro ⟨k,hk⟩;induction k with
   | zero=>exact G3
   | succ k ih =>
    have h1:=zA (BG ⟨k,by omega⟩)
    have h2 : (⟨(k+1) % (2*m),k_ _ wo⟩ : Fin (2*m))=⟨k+1,hk⟩:=f_ (o_ hk)
    have ihk:=ih (by omega);rw[h2] at h1;dsimp only at ihk h1 ⊢;rw[ihk] at h1;omega
  have AB : ∀ k : Fin (2*m), s(qA (g k),
   qA (g ⟨(k.1+1) % (2*m),k_ _ wo⟩)) ∈ faceEdges n f :=
   fun k=>mem_biUnion.mpr ⟨_,(A6 _).mpr ⟨k,rfl⟩, mem_image.mpr ⟨_,n_
    ⟨(A6 _).mpr ⟨_,rfl⟩,(xP _ _).mpr (BG k)⟩,rfl⟩⟩
  let W4 : Fin m → Fin m:=fun t=>⟨m-1 - t.1,by omega⟩
  let bF : Fin m → qR n:=fun t =>
   ⟨g ⟨2*(W4 t).1,by have:=t.2;dsimp[W4];omega⟩,by rw[yB];dsimp;omega⟩
  let wF : Fin m → xC n:=fun t =>
   ⟨g ⟨2*(W4 t).1+1,by have:=t.2;dsimp[W4];omega⟩,by rw[yB];dsimp;omega⟩
  have ZJ : ∀ t : Fin m, (⟨(2*(W4 ⟨(t.1+1) % m,k_ _ (by omega)⟩).1+2) % (2*m),
        k_ _ wo⟩ : Fin (2*m))=⟨2*(W4 t).1,by omega⟩:=fun t=>by
    apply Fin.ext;dsimp only[W4];by_cases ht : t.1+1 < m
    · rw[o_ ht,o_ (by omega)];omega
    · rw[show t.1+1=m by omega,mod_self,
          show 2*(m-1-0)+2=2*m by omega,mod_self];omega
  refine kd hm U9 Vr M M' bF
   (fun WR WS h=>f_ (by
    have:=xw (Q6 (c_ qy h));dsimp[W4] at this;omega))
   wF (fun t=>(xQ M _ _).mpr (B0 (W4 t)).1)
   (fun t=>(xQ M' _ _).mpr ?_)
   (fun x hx=>(xQ M' x _).mpr ?_) ?_
  · let t' : Fin m:=⟨(t.1+1) % m,k_ _ (by omega)⟩
    rw[BP,qq,xg];refine B_ ⟨?_,?_⟩
    · have h1:=AB ⟨2*(W4 t').1+1,by have:=(W4 t').2;omega⟩
      have he : (⟨(2*(W4 t').1+1+1) % (2*m),k_ _ wo⟩ : Fin (2*m)) =
          ⟨2*(W4 t).1,by have:=(W4 t).2;omega⟩:=ZJ t
      rwa [he] at h1
    · have h1:=(B0 (W4 t')).2
      have he : (⟨(2*(W4 t').1+2) % (2*m),k_ _ wo⟩ : Fin (2*m)) =
          ⟨2*(W4 t).1,by have:=(W4 t).2;omega⟩:=ZJ t
      rwa [he] at h1
  · have CZ:=zB M x
    have JB : qA x.1 ∉ W_ n f:=by
      intro GD;rcases (A6 x.1).mp GD with ⟨k,DG⟩
      have Ua : k.1 % 2=0:=(yB k).symm.trans (DG▸x.2)
      exact hx ⟨m-1 - k.1/2,by have:=k.2;omega⟩
        (s_ (DG.trans (c_ g (f_ (by have:=k.2;dsimp[W4];omega)))))
    have VJ : s(qA x.1,qA (qH M x).1) ∉ faceEdges n f:=by
      intro C6;simp only[faceEdges,mem_biUnion,mem_image, mem_filter] at C6
      rcases C6 with ⟨a,ha,b,⟨hb,_⟩,he⟩;rcases eq_iff.mp he with ⟨rfl,_⟩|⟨_,rfl⟩
      · exact JB ha
      · exact JB hb
    rw[BP,qq];exact A_ ⟨CZ.2,VJ⟩
  · rw[← Bi]
    have wz : ∀ t : Fin m, qF (bF t).1 (wF ⟨(t.1+1) % m,k_ _ (by omega)⟩).1 =
          qF (g ⟨2*(W4 ⟨(t.1+1) % m,k_ _ (by omega)⟩).1+1,by omega⟩)
            (g ⟨(2*(W4 ⟨(t.1+1) % m,k_ _ (by omega)⟩).1+2) % (2*m), k_ _ wo⟩):=fun t=>by
      rw[jX];exact c_ (qF _) (c_ g (ZJ t).symm)
    simp_rw [wz,prod_mul_distrib];let sh1 : Fin m ≃ Fin m:=ofBijective
      (fun t=>⟨(t.1+1) % m,k_ _ (by omega)⟩)
      ((xd _).mpr ⟨fun a b h=>f_ (by
        have hv:=xw h;dsimp at hv
        have fm : ∀ x < m,(x+1) % m=if x+1 < m then x+1 else 0:=fun x _=>by
          split_ifs with g;exacts [o_ g,
            by rw[show x+1=m by omega,mod_self]]
        rw[fm a.1 a.2,fm b.1 b.2] at hv;split_ifs at hv<;>omega),rfl⟩)
    have Kx : (∏ i : Fin m, qF (g ⟨2*(W4 ⟨(i.1+1) % m,k_ _ (by omega)⟩).1+1,
            by have:=(W4 ⟨(i.1+1) % m,k_ _ (by omega)⟩).2;omega⟩)
          (g ⟨(2*(W4 ⟨(i.1+1) % m,k_ _ (by omega)⟩).1+2) % (2*m), k_ _ wo⟩)) =
        ∏ s : Fin m,qF (g ⟨2*(W4 s).1+1,by have:=(W4 s).2;omega⟩)
          (g ⟨(2*(W4 s).1+2) % (2*m),k_ _ wo⟩) :=
      prod_comp sh1 (fun s : Fin m=>qF (g ⟨2*(W4 s).1+1,by have:=(W4 s).2;omega⟩)
          (g ⟨(2*(W4 s).1+2) % (2*m),k_ _ wo⟩))
    rw[Kx,← prod_mul_distrib];let W2 : Fin m ⊕ Fin m ≃ Fin (2*m) :=
      { toFun:=fun z=>z.elim (fun t=>⟨2*(W4 t).1,by omega⟩)
          (fun t=>⟨2*(W4 t).1+1,by omega⟩)
        invFun:=fun k=>if k.1 % 2=0
          then inl ⟨m-1 - k.1/2,by omega⟩
          else inr ⟨m-1 - k.1/2,by omega⟩
        left_inv:=fun z=>by
          rcases z with t|t<;>(have:=t.2;dsimp[W4])
          · rw[if_pos (by omega)];exact c_ inl (f_ (by dsimp;omega))
          · rw[if_neg (by omega)];exact c_ inr (f_ (by dsimp;omega))
        right_inv:=fun k=>by
          have:=k.2;dsimp[W4];split_ifs with h<;>exact f_ (by dsimp;omega) }
    rw[← prod_comp W2,Fintype.prod_sum_type,← prod_mul_distrib]
    refine prod_congr rfl fun t _=>?_
    dsimp only[W2,Sum.elim_inl,Sum.elim_inr,bF,wF]
    have Aa : (⟨2*(W4 t).1+1,by have:=(W4 t).2;omega⟩ : Fin (2*m)) =
        ⟨(2*(W4 t).1+1) % (2*m),k_ _ wo⟩ :=
      f_ (o_ (by have:=(W4 t).2;omega)).symm
    exact c_
      (fun z=>qF (g ⟨2*(W4 t).1,by have:=(W4 t).2;omega⟩) (g z)*_) Aa
 let sh:ℕ → Fin (2*m):=fun a=>⟨a % (2*m),k_ _ wo⟩
 have Zx : ∀ a b:ℕ,a % (2*m)=b % (2*m) → sh a=sh b:=fun _ _ h=>f_ h
 have Ay : ∀ x,x<4*m → x % (2*m)=if x<2*m then x else x - 2*m:=fun x hx=>by
  by_cases g : x<2*m
  · rw[if_pos g];exact o_ g
  · rw[if_neg g]
    conv_lhs=>rw[show x=(x - 2*m)+2*m by omega]
    rw[j_,o_ (by omega)]
 have hPt : ∀ a:ℕ, s(qA (c (sh a)),qA (c (sh (a+1)))) ∈ M.1 ∨
  s(qA (c (sh (a+2*m-1))),qA (c (sh a))) ∈ M.1:=by
  intro a;obtain ⟨v,DD,CC⟩:=UB _ ((ws (c (sh a))).mpr ⟨_,rfl⟩)
  have E2 : v=qA (x9 v):=((q9 n).right_inv v).symm
  rw[E2] at DD CC;rcases (ws _).mp DD with ⟨l,hl⟩;rw[hl] at CC;have wp : qI (c (sh a)) (c l):=by
   rcases M.2.1 _ CC with ⟨p,q,Bb,he⟩;rcases eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact (xP _ _).mp Bb
   · exact (xP _ _).mp (zn Bb)
  rcases B8 (sh a) l wp with h1|h2
  · have U5 : l=sh (a+1):=f_ (by dsimp[sh] at h1 ⊢;rw[h1,mod_add_mod])
    exact A_ (U5▸CC)
  · have U5 : l=sh (a+2*m-1):=f_ (by
      have hl2:=l.2;have AU:=h_ a (2*m);have hr:=k_ a wo;dsimp only[sh] at h2 ⊢
      have Ek:=Ay (l.1+1) (by omega);rw[Ek] at h2;clear Ek
      have he : a+2*m - 1=(a % (2*m)+(2*m-1))+(2*m)*(a/(2*m)):=by
        set r0:=a % (2*m);set q0:=a/(2*m);omega
      rw[he,Nat.add_mul_mod_self_left,Ay (a % (2*m)+(2*m-1)) (by omega)]
      set r0:=a % (2*m)
      by_cases g1 : l.1+1<2*m<;>by_cases g2 : r0+(2*m-1)<2*m <;>
        simp only[g1,g2,↓reduceIte] at h2 ⊢<;>omega)
    rw[U5,xg] at CC;exact B_ CC
 have yp : ∀ a:ℕ,(⟨((sh a).1+1) % (2*m),k_ _ wo⟩ : Fin (2*m)) =
  sh (a+1):=fun a=>f_ (mod_add_mod a (2*m) 1)
 have kU : ∀ a:ℕ, s(qA (c (sh a)),qA (c (sh (a+1)))) ∈ M.1 →
  s(qA (c (sh (a+1))),qA (c (sh (a+2)))) ∉ M.1:=by
  intro a h1 h2;obtain ⟨_,_,hz⟩:=x5 M (c (sh (a+1)));have Bl : qI (c (sh (a+1))) (c (sh a)) :=
   zM (by simpa only[yp] using Uf (sh a))
  have E0 : qI (c (sh (a+1))) (c (sh (a+2))):=by
   simpa only[yp,show a+1+1=a+2 by omega] using Uf (sh (a+1))
  have e1:=hz (c (sh a)) ⟨Bl,by rwa [xg]⟩;have e2:=hz (c (sh (a+2))) ⟨E0,h2⟩
  have hv : a % (2*m)=(a+2) % (2*m):=xw (Am (e1.trans e2.symm))
  have hr:=k_ a wo;rw[← mod_add_mod,Ay (a % (2*m)+2) (by omega)] at hv;set r0:=a % (2*m)
  by_cases g : r0+2<2*m<;>simp only[g,↓reduceIte] at hv<;>omega
 have Jy : ∀ a:ℕ, s(qA (c (sh a)),qA (c (sh (a+1)))) ∈ M.1 →
  s(qA (c (sh (a+2))),qA (c (sh (a+3)))) ∈ M.1:=by
  intro a ha;rcases hPt (a+2) with h1|h2
  · exact h1
  · have he : sh (a+2+2*m-1)=sh (a+1):=Zx _ _ (by
      rw[show a+2+2*m - 1=(a+1)+2*m by omega,j_])
    rw[he] at h2;exact absurd h2 (kU a ha)
 have h01 : s(qA (c (sh 0)),qA (c (sh 1))) ∈ M.1∨s(qA (c (sh 1)),qA (c (sh 2))) ∈ M.1:=by
  rcases hPt 1 with h1|h2
  · exact B_ h1
  · have he : sh (1+2*m-1)=sh 0:=Zx _ _ (by
      rw[show 1+2*m - 1=2*m by omega,mod_self,zero_mod])
    rw[he] at h2;exact A_ h2
 let J:ℕ:=if s(qA (c (sh 0)),qA (c (sh 1))) ∈ M.1 then 0 else 1
 have hδM : ∀ j:ℕ, s(qA (c (sh (J+2*j))),qA (c (sh (J+2*j+1)))) ∈ M.1:=by
  intro j;induction j with
  | zero =>
   dsimp only[J];split_ifs with h0
   · exact h0
   · exact h01.resolve_left h0
  | succ j ih =>
   simpa only[show J+2*(j+1)=J+2*j+2 by omega,
     show J+2*(j+1)+1=J+2*j+3 by omega] using Jy (J+2*j) ih
 have hδ1 : J≤1:=by dsimp[J];split_ifs<;>omega
 by_cases hp : Q_ (c (sh J))=0
 · have heT : ∀ a:ℕ,(J+a % (2*m)) % (2*m)=(J+a) % (2*m) :=
     fun a=>Nat.add_mod_mod J a (2*m)
   obtain ⟨e,Ut⟩ : ∃ e : Fin (2*m) ≃ Fin (2*m),∀ k,e k=sh (J+k.1) :=
     ⟨ofBijective (fun k=>sh (J+k.1))
       ((xd _).mpr ⟨fun a b h=>f_ (by
         have:=a.2;have:=b.2;have hv:=xw h;dsimp only[sh] at hv
         rw[Ay _ (by omega),Ay _ (by omega)] at hv;split_ifs at hv<;>omega),rfl⟩),
      fun _=>rfl⟩
   have heS : ∀ k : Fin (2*m),e ⟨(k.1+1) % (2*m),k_ _ wo⟩ =
       ⟨((e k).1+1) % (2*m),k_ _ wo⟩:=fun k=>f_ (by
     simp only[Ut,sh];rw[heT,mod_add_mod,add_assoc])
   refine Zy (c ∘ e) (Am.comp e.injective)
     (fun k=>by dsimp only[comp_apply];rw[heS k];exact Uf (e k))
     (fun x=>(ws x).trans ⟨fun ⟨k,hk⟩ => ⟨e.symm k,hk.trans (c_ c (e.apply_symm_apply k).symm)⟩,
       fun ⟨k,hk⟩ => ⟨e k,hk⟩⟩)
     (by
       symm;rw[← AK,← prod_comp e];refine prod_congr rfl fun k _=>?_
       dsimp only[comp_apply];rw[heS k])
     (fun t=>⟨by dsimp only[comp_apply];rw[Ut,Ut,← add_assoc];exact hδM t.1,by
       have he : e ⟨(2*t.1+2) % (2*m),k_ _ wo⟩ = sh (J+2*t.1+2) :=
         f_ (by simp only[Ut,sh];rw[heT,← add_assoc])
       dsimp only[comp_apply];rw[Ut,he,← add_assoc];exact kU (J+2*t.1) (hδM t.1)⟩)
     (by
       have he : e ⟨0,wo⟩ = sh J:=f_ (by simp only[Ut,sh,add_zero])
       dsimp only[comp_apply];rwa [he])
 · have AY : Q_ (c (sh (J+1)))=0:=by
     have h1:=zA (by simpa only[yp] using Uf (sh J));have : Q_ (c (sh J))<2:=k_ _ (by omega)
     omega
   have hrI : ∀ k : Fin (2*m),
       (J+1+2*m - (J+1+2*m - k.1) % (2*m)) % (2*m)=k.1:=fun k=>by
     have hk:=k.2;rw[Ay (J+1+2*m - k.1) (by omega)]
     by_cases g : J+1+2*m - k.1<2*m<;>simp only[g,↓reduceIte] <;>
       (rw[Ay _ (by omega)];split_ifs<;>omega)
   obtain ⟨e,Ut⟩ : ∃ e : Fin (2*m) ≃ Fin (2*m),∀ k,e k=sh (J+1+2*m - k.1) :=
     ⟨⟨fun k=>sh (J+1+2*m - k.1),fun k=>sh (J+1+2*m - k.1),
       fun k=>f_ (hrI k),fun k=>f_ (hrI k)⟩,fun _=>rfl⟩
   have hsE : ∀ k : Fin (2*m), (⟨((e ⟨(k.1+1) % (2*m),k_ _ wo⟩).1+1) % (2*m),
         k_ _ wo⟩ : Fin (2*m))=e k:=fun k =>
     f_ (by
       have hk:=k.2;simp only[Ut,sh];rw[mod_add_mod];by_cases g : k.1+1<2*m
       · rw[o_ g,show J+1+2*m - (k.1+1)+1=J+1+2*m - k.1 by omega]
       · rw[show k.1+1=2*m by omega,mod_self,Nat.sub_zero,
           show J+1+2*m+1=(J+2)+2*m by omega,j_,
           show J+1+2*m - k.1=J+2 by omega])
   refine Zy (c ∘ e) (Am.comp e.injective)
     (fun k=>zM (by
       have:=Uf (e ⟨(k.1+1) % (2*m),k_ _ wo⟩)
       rwa [hsE k] at this))
     (fun x=>(ws x).trans ⟨fun ⟨k,hk⟩ => ⟨e.symm k,hk.trans (c_ c (e.apply_symm_apply k).symm)⟩,
       fun ⟨k,hk⟩ => ⟨e k,hk⟩⟩)
     (by
       rw[← AK];let er : Fin (2*m) ≃ Fin (2*m) :=
         (ofBijective (fun k : Fin (2*m)=>⟨(k.1+1) % (2*m),k_ _ wo⟩)
           ((xd _).mpr
             ⟨fun a b h=>f_ (by
               have:=a.2;have:=b.2;have hv:=xw h;dsimp at hv
               rw[Ay _ (by omega),Ay _ (by omega)] at hv;split_ifs at hv<;>omega), rfl⟩)).trans e
       symm;rw[← prod_comp er];refine prod_congr rfl fun k _=>?_
       have h1 : er k=e ⟨(k.1+1) % (2*m),k_ _ wo⟩:=rfl
       dsimp only[comp_apply];rw[h1,hsE k,jX])
     (fun t=>by
       have ht:=t.2;let j:ℕ:=m - t.1
       have h0 : e ⟨2*t.1,by omega⟩ = sh (J+2*j+1):=by
         rw[Ut];exact c_ sh (by dsimp only[j];omega)
       have h1 : e ⟨2*t.1+1,by omega⟩ = sh (J+2*j):=by
         rw[Ut];exact c_ sh (by dsimp only[j];omega)
       let j' : ℕ:=m-1 - t.1
       have AR : e ⟨2*t.1+1,by omega⟩ = sh (J+2*j' + 2):=by
         rw[Ut];exact c_ sh (by dsimp only[j'];omega)
       have Df : e ⟨(2*t.1+2) % (2*m),k_ _ wo⟩ = sh (J+2*j' + 1):=by
         rw[Ut];apply Fin.ext;dsimp only[sh,j'];by_cases AI : t.1+1=m
         · rw[show 2*t.1+2=2*m by omega,mod_self,Nat.sub_zero,j_,
             show m-1 - t.1=0 by omega,mul_zero,add_zero]
         · rw[o_ (show 2*t.1+2<2*m by omega)]
           exact c_ (· % (2*m)) (by omega)
       dsimp only[comp_apply];refine ⟨by rw[h0,h1,xg];exact hδM j,
         by rw[AR,Df,xg];exact kU (J+2*j') (hδM j')⟩)
     (by
       have he : e ⟨0,wo⟩ = sh (J+1):=by
         rw[Ut];exact f_ (by dsimp only[sh];rw[Nat.sub_zero,j_])
       dsimp only[comp_apply];rwa [he])
private lemma kg {n : ℕ} (hn : 1 ≤ n) (Vr : qR n ≃ xC n) (f : F_ n) (M : D_ n) :
 xO n Vr ⟨R_ n f M.1, zU hn f M⟩ = xO n Vr M := by
 set M' : D_ n:=⟨R_ n f M.1,zU hn f M⟩
 by_cases UB : ∀ u ∈ W_ n f,∃ v ∈ W_ n f,s(u,v) ∈ M.1
 · cases f with
   | inr uv =>
       have h1u:=uv.1.2;have h1v:=uv.2.2;let c : Fin (2*2) → qB n:=fun k =>
         ⟨(⟨uv.1.1+1,by omega⟩,⟨uv.2.1+1,by omega⟩,k),by dsimp only;omega⟩
       refine ke hn (m:=2) (by omega) ⟨1,rfl⟩ Vr (inr uv) M UB c
         (fun a b h=>f_ (c_ (fun x : qB n=>x.1.2.2.1) h))
         (fun k=>A_ ⟨rfl,rfl,A_ rfl⟩)
         (fun k l h=>by
           rcases h with ⟨_,_,g⟩|⟨_,g⟩|⟨_,g⟩<;>dsimp only[c] at g<;>omega)
         (fun x=>(zP uv x).trans ⟨fun ⟨h1,h2⟩ => ⟨x.1.2.2,s_ (p_ (f_ h1) (p_ (f_ h2) rfl))⟩,
           fun ⟨k,hk⟩ => by rw[hk];exact ⟨rfl,rfl⟩⟩) ?_
       have hs : ∀ k : Fin 4,qF (c k) (c ⟨(k.1+1) % 4,by omega⟩) =
           if k.1=3 then -1 else 1:=fun k=>by
         fin_cases k<;>(dsimp only[c,qF,qI];norm_num)
       change ∏ k : Fin 4,qF (c k) (c ⟨(k.1+1) % 4,by omega⟩) = -1
       rw[Fin.prod_univ_four,hs 0,hs 1,hs 2,hs 3];norm_num
   | inl ij =>
       have hiu:=ij.1.2;have hiv:=ij.2.2
       obtain ⟨c,U2⟩ : ∃ c : Fin (2*4) → qB n,∀ k : Fin (2*4),
           (c k).1.1.1=ij.1.1+(if 1 ≤ k.1∧k.1≤4 then 1 else 0) ∧
           (c k).1.2.1.1=ij.2.1+(if 3 ≤ k.1∧k.1≤6 then 1 else 0) ∧
           (c k).1.2.2.1=(k.1/2+2*(k.1 % 2)) % 4 :=
         ⟨fun k=>⟨(⟨ij.1.1+if 1 ≤ k.1∧k.1≤4 then 1 else 0,by split_ifs<;>omega⟩,
           ⟨ij.2.1+if 3 ≤ k.1∧k.1≤6 then 1 else 0,by split_ifs<;>omega⟩,
           ⟨(k.1/2+2*(k.1 % 2)) % 4,by omega⟩),
           by fin_cases k<;>(dsimp only[xD];norm_num;first | done | omega)⟩,
          fun _=>⟨rfl,rfl,rfl⟩⟩
       have hd : ∀ k : Fin (2*4),(k.1/2+2*(k.1 % 2)) % 4 =
           if k.1=0∨k.1=5 then 0 else if k.1=2∨k.1=7 then 1
           else if k.1=1∨k.1=4 then 2 else 3:=fun k=>by fin_cases k<;>rfl
       refine ke hn (m:=4) (by omega) ⟨2,rfl⟩ Vr (inl ij) M UB c
         (fun a b h=>f_ (by
           have : a.1<8:=a.2;have : b.1<8:=b.2
           have g1:=(U2 a).1.symm.trans
             ((c_ (fun x : qB n=>x.1.1.1) h).trans (U2 b).1)
           have g2:=(U2 a).2.1.symm.trans
             ((c_ (fun x : qB n=>x.1.2.1.1) h).trans (U2 b).2.1)
           have g3:=(hd a).symm.trans ((U2 a).2.2.symm.trans
             ((c_ (fun x : qB n=>x.1.2.2.1) h).trans ((U2 b).2.2.trans (hd b))))
           split_ifs at g1<;>first | omega | (split_ifs at g2<;>(split_ifs at g3<;>omega))))
         (fun k=>by
           dsimp only[qI];simp only[ext_iff,(U2 _).1,(U2 _).2.1,(U2 _).2.2]
           fin_cases k<;>norm_num)
         (fun k l h=>by
           dsimp only[qI] at h
           simp only[ext_iff,(U2 _).1,(U2 _).2.1,(U2 _).2.2,add_left_cancel_iff] at h ⊢
           revert h;fin_cases k<;>fin_cases l<;>norm_num)
         (fun x=>(zH ij x).trans ⟨fun hx=>by
           have yO : ∀ k : Fin (2*4),x.1.1.1=ij.1.1+(if 1 ≤ k.1∧k.1≤4 then 1 else 0) →
               x.1.2.1.1=ij.2.1+(if 3 ≤ k.1∧k.1≤6 then 1 else 0) →
               x.1.2.2.1=(k.1/2+2*(k.1 % 2)) % 4 → x=c k:=fun k a b g =>
             s_ (p_ (f_ (a.trans (U2 k).1.symm))
               (p_ (f_ (b.trans (U2 k).2.1.symm)) (f_ (g.trans (U2 k).2.2.symm))))
           rcases hx with ⟨a,b,g|g⟩|⟨a,b,g|g⟩|⟨a,b,g|g⟩|⟨a,b,g|g⟩
           exacts [⟨0,yO 0 a b g⟩,⟨7,yO 7 a b g⟩,⟨2,yO 2 a b g⟩,
             ⟨1,yO 1 a b g⟩,⟨4,yO 4 a b g⟩,⟨3,yO 3 a b g⟩, ⟨6,yO 6 a b g⟩,⟨5,yO 5 a b g⟩],
           fun ⟨k,hk⟩ => by
             rw[hk,(U2 k).1,(U2 k).2.1,(U2 k).2.2];fin_cases k<;>norm_num⟩) ?_
       change ∏ k : Fin 8,qF (c k) (c ⟨(k.1+1) % 8,by omega⟩) = -1;rw[Fin.prod_univ_eight]
       have he : ∀ k : Fin (2*4),qF (c k) (c ⟨(k.1+1) % 8,by omega⟩) =
           if k.1=5 then -1 else 1:=fun k=>by
         have h1:=U2 k;have h2:=U2 ⟨(k.1+1) % 8,by omega⟩
         simp only[qF,qI,ext_iff,h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2];fin_cases k<;>norm_num
       rw[he 0,he 1,he 2,he 3,he 4,he 5,he 6,he 7];norm_num
 · have : M' = M:=s_ (if_neg UB);rw[this]
private lemma kh {n : ℕ} (hn : 1 ≤ n) (Vr : qR n ≃ xC n) (M M' : D_ n) :
 xO n Vr M = xO n Vr M' := by
 have Jp : ∀ t:ℕ,∀ A B : D_ n,0 < xm n t A B → xO n Vr A=xO n Vr B:=by
  intro t;induction t with
  | zero =>
   intro A B h;simp only[faceFlipPow] at h;split_ifs at h with he
   · rw[he]
   · linarith
  | succ t ih =>
   intro A B h;simp only[faceFlipPow] at h;obtain ⟨K,_,hK⟩:=qs h.ne'
   have h1 : 0 < xm n t A K:=by
    have A3 : 0 ≤ xm n t A K:=by
     rw[jG];exact jJ (jF n) t A K
    exact lt_of_le_of_ne A3 (qw hK).symm
   have h2 : 0 < S_ n K B:=lt_of_le_of_ne (jF n K B) (qt hK).symm
   dsimp only[S_,faceFlipStep] at h2;have y6 : 0<(u_ fun f : F_ n =>
    R_ n f K.1=B.1).card:=by
    by_contra hc;simp only[not_lt,Nat.le_zero] at hc;rw[hc] at h2;norm_num at h2
   obtain ⟨f,hf⟩:=card_pos.mp y6;have hB : B=⟨R_ n f K.1,zU hn f K⟩:=s_ (m_ hf).2.symm
   rw[ih A K h1,hB,kg hn Vr f K]
 obtain ⟨t,ht⟩:=ji hn M M';exact Jp t M M' ht
private lemma ki {n : ℕ} (hn : 1 ≤ n)
 {ι : Type*} [Fintype ι] [DecidableEq ι]
 (eB : ι ≃ qR n) (eW : ι ≃ xC n)
 (wm : qR n → xC n → Prop)
 [∀ b w, Decidable (wm b w)] :
 ((u_ fun M : D_ n => ∀ b : qR n, wm b (qH M b)).card : ℝ) =
  |(of fun i j : ι =>
   if wm (eB i) (eW j) then qF (eB i).1 (eW j).1 else 0).det| := by
 let Vr : qR n ≃ xC n:=eB.symm.trans eW
 obtain ⟨Vb,hK₀⟩ : ∃ Vb : Matrix ι ι ℝ,∀ i j,
  Vb i j=if wm (eB i) (eW j) then qF (eB i).1 (eW j).1 else 0 :=
  ⟨_,fun _ _=>rfl⟩
 rw[show (of fun i j : ι => if wm (eB i) (eW j) then qF (eB i).1 (eW j).1 else 0) =
  Vb from Matrix.ext fun i j=>(hK₀ i j).symm]
 let Vd : D_ n:=Classical.choice (k3 n)
 set ε : ℝ:=xO n Vr Vd
 have hε : |ε| = 1:=by
  rcases kc n Vr Vd with h|h <;>
   (change |xO n Vr Vd| = 1;rw[h];norm_num)
 let Yl:=u_ fun M : D_ n => ∀ b : qR n,wm b (qH M b);let S_σ:=u_ fun σ : Perm ι =>
  ∀ i : ι,wm (eB i) (eW (σ i))∧qI (eB i).1 (eW (σ i)).1
 have GG : Vb.det = ∑ σ ∈ S_σ,Perm.sign σ • ∏ i : ι,Vb i (σ i):=by
  rw[← Matrix.det_transpose,det_apply];refine (sum_subset (subset_univ _) fun σ _ yf=>?_).symm
  have UH : ∃ i : ι,Vb i (σ i)=0:=by
   by_contra Yw
   refine yf ((xz (fun i=>?_)))
   have hi : Vb i (σ i)≠0:=fun h=>Yw ⟨i,h⟩
   rw[hK₀] at hi;by_cases ha : wm (eB i) (eW (σ i))
   · rw[if_pos ha] at hi;exact ⟨ha,(jP _ _).mp hi⟩
   · exact absurd (if_neg ha) hi
  rcases UH with ⟨i,hi⟩;simp_rw [qg];rw[prod_eq_zero (w_ i) hi,smul_zero]
 rw[GG];have haO : ∀ {σ},σ ∈ S_σ → ∀ b,qI b.1 ((eB.symm.trans (σ.trans eW)) b).1 :=
  fun hσ b=>by
   have h:=((m_ hσ).2 (eB.symm b)).2;simp only[trans_apply,qf] at h ⊢;exact h
 have ZZ : (∑ σ ∈ S_σ,Perm.sign σ • ∏ i : ι,Vb i (σ i)) = ∑ _ ∈ Yl,ε:=by
  refine sum_bij
   (fun σ hσ => kA n (eB.symm.trans (σ.trans eW)) (haO hσ))
   (fun σ hσ => n_ ⟨w_ _,fun b=>by
    rw[jO];simpa only[trans_apply,qf] using
     ((m_ hσ).2 (eB.symm b)).1⟩)
   (fun σ₁ Vw σ₂ Vx Yu=>Equiv.ext fun i=>eW.injective (by
    have h:=(jO n _ (haO Vw) (eB i)).symm.trans
     ((c_ (fun M=>qH M (eB i)) Yu).trans
      (jO n _ (haO Vx) (eB i)))
    simpa only[trans_apply,symm_apply_apply] using h))
   (fun M hM=>by
    let σ : Perm ι:=eB.trans ((qH M).trans eW.symm)
    refine ⟨σ,(xz (fun i=>?_)), ka n fun b=>?_⟩
    · dsimp only[σ];simp only[trans_apply,qf]
      exact ⟨(m_ hM).2 (eB i),(zB M (eB i)).1⟩
    · rw[jO]
      simp only[σ,trans_apply,qf])
   (fun σ hσ => by
    set Mσ:=kA n (eB.symm.trans (σ.trans eW)) (haO hσ)
    have Ki : ∀ b,qH Mσ b=eW (σ (eB.symm b)):=jO n _ (haO hσ)
    have hσeq : (qH Mσ).trans Vr.symm=eB.permCongr σ:=Equiv.ext fun b=>by
     simp only[Vr,Equiv.permCongr_apply,trans_apply,Equiv.symm_trans_apply,
      Equiv.symm_symm,Ki b,symm_apply_apply]
    have ZF : (Perm.sign σ • ∏ i : ι,Vb i (σ i))=xO n Vr Mσ:=by
     rw[Units.smul_def,zsmul_eq_mul];dsimp only[xO];rw[hσeq,Perm.sign_permCongr eB σ]
     refine c_ (_ * ·) ((eB.prod_comp fun b=>qF b.1 (qH Mσ b).1).symm.trans
      (prod_congr rfl fun i _=>?_)).symm
     rw[Ki (eB i),eB.symm_apply_apply,hK₀,if_pos ((m_ hσ).2 i).1]
    rw[ZF];exact kh hn Vr Mσ Vd)
 rw[ZZ,xy,abs_mul,hε,mul_one, abs_of_nonneg (cast_nonneg _)]
private def q8 {n : ℕ} (hn : 1 ≤ n) (t : xp n) : qB n × qB n := if h0 : t.1 < n then
 (⟨(⟨t.1,by omega⟩,⟨0,by omega⟩,0),by dsimp;omega⟩,
  ⟨(⟨t.1+1,by omega⟩,⟨0,by omega⟩,2),by dsimp;omega⟩)
 else if h1 : t.1<2*n then
  let v:=t.1 - n
  (⟨(⟨n,by omega⟩,⟨v,by omega⟩,1),by dsimp;omega⟩,
   ⟨(⟨n,by omega⟩,⟨v+1,by omega⟩,3),by dsimp;omega⟩)
 else if h2 : t.1<3*n then
  let u:=3*n-1 - t.1
  (⟨(⟨u+1,by omega⟩,⟨n,by omega⟩,2),by dsimp only[val_two];omega⟩,
   ⟨(⟨u,by omega⟩,⟨n,by omega⟩,0),by dsimp;omega⟩)
 else
  let v:=4*n-1 - t.1
  (⟨(⟨0,by omega⟩,⟨v+1,by omega⟩,3),by dsimp;omega⟩,
   ⟨(⟨0,by omega⟩,⟨v,by omega⟩,1),by dsimp;omega⟩)
private def xF {n : ℕ} (hn : 1 ≤ n) (t : xp n) : xq n := s(qA (q8 hn t).1,qA (q8 hn t).2)
private def zO {n : ℕ} (t : xp n) : Bool := if t.1 < n then t.1 % 2 == 0
 else if t.1<2*n then (t.1+1) % 2 == 0
 else if t.1<3*n then t.1 % 2 == 0
 else (t.1+1) % 2 == 0
private def qN {n : ℕ} (hn : 1 ≤ n) (M : xr n) (t : xp n) : ℕ :=
 let Yh : Bool:=if xF hn t ∈ M then true else false
 if Yh == zO t then 0 else 1
private def q6 {n : ℕ} (hn : 1 ≤ n) (M : xr n) : ℕ := ∑ t : xp n,qN hn M t
private lemma jY {n : ℕ} (hn : 1 ≤ n) (M : xr n)
 (t : xp n) : qN hn M t ≤ 1 := by
 dsimp only[qN];split_ifs<;>omega
private lemma kj {n : ℕ} (hn : 2 ≤ n) (f : F_ n) (M : xr n) : ((q6 (by omega) (R_ n f M) : ℤ) -
 (q6 (by omega) M : ℤ)).natAbs ≤ 2 := by
 have Yq : 1 ≤ n:=by omega
 by_cases UB : ∀ u ∈ W_ n f,∃ v ∈ W_ n f,s(u,v) ∈ M
 · have y8 : R_ n f M=symmDiff M (faceEdges n f):=if_pos UB
   have XH : ∀ t : xp n, qA (q8 Yq t).1 ∉ W_ n f → qN Yq (R_ n f M) t=qN Yq M t:=by
     intro t yf;have BR : xF Yq t ∉ faceEdges n f:=by
       intro AB;rcases mem_biUnion.mp AB with ⟨u,hu,UJ⟩;rcases i_ UJ with ⟨v,hv,Yu⟩
       rcases eq_iff.mp Yu with ⟨h1,_⟩|⟨_,h2⟩
       · exact yf (h1▸hu)
       · exact yf (h2▸(m_ hv).1)
     have yE : xF Yq t ∈ R_ n f M ↔ xF Yq t ∈ M:=by
       rw[y8,qq];exact ⟨fun h=>h.elim And.left fun h2=>absurd h2.1 BR, fun hm=>A_ ⟨hm,BR⟩⟩
     dsimp only[qN];simp only[yE]
   have j6 : (u_ fun t : xp n=>qA (q8 Yq t).1 ∈ W_ n f).card≤2:=by
     cases f with
     | inr uv =>
         have J4 : (u_ fun t : xp n=>qA (q8 Yq t).1 ∈ W_ n (inr uv)) = ∅:=by
           ext t;simp only[xx, notMem_empty,iff_false,zP]
           have h1 : uv.1.1 < n - 1:=uv.1.2;have h2 : uv.2.1 < n - 1:=uv.2.2;have:=t.2
           dsimp only[q8];split_ifs<;>(dsimp only;rintro ⟨a,b⟩;omega)
         rw[J4,card_empty];omega
     | inl ij =>
         rcases ij with ⟨i,j⟩;let tS : xp n:=⟨i.1,by omega⟩
         let tE : xp n:=⟨n+j.1,by omega⟩
         let tN : xp n:=⟨3*n-1 - i.1,by omega⟩
         let tW : xp n:=⟨4*n-1 - j.1,by omega⟩
         let KW : Finset (xp n) :=
           (if j.1=0 then {tS} else {tN}) ∪ (if i.1=0 then {tW} else {tE})
         have wr : (u_ fun t : xp n=>qA (q8 Yq t).1 ∈ W_ n (inl (i,j))) ⊆ KW:=by
           intro t ht;have hm:=(zH (i,j) (q8 Yq t).1).mp
             (m_ ht).2
           simp only[KW,mem_union]
           have:=t.2;have:=i.2;have:=j.2;dsimp only at hm;by_cases h0 : t.1 < n
           · have ⟨a,b,g⟩ : (q8 Yq t).1.1.1.1=t.1 ∧
                 (q8 Yq t).1.1.2.1.1=0∧(q8 Yq t).1.1.2.2.1=0:=by
               dsimp only[q8];rw[dif_pos h0];exact ⟨rfl,rfl,rfl⟩
             rw[a,b,g] at hm;rw[if_pos (by omega : j.1=0)]
             exact A_ (qp.mpr (f_ (by dsimp only[tS];omega)))
           · by_cases h1 : t.1<2*n
             · have ⟨a,b,g⟩ : (q8 Yq t).1.1.1.1=n ∧
                   (q8 Yq t).1.1.2.1.1=t.1 - n∧(q8 Yq t).1.1.2.2.1=1:=by
                 dsimp only[q8];rw[dif_neg h0,dif_pos h1];exact ⟨rfl,rfl,rfl⟩
               rw[a,b,g] at hm;rw[if_neg (by omega : i.1≠0)]
               exact B_ (qp.mpr (f_ (by dsimp only[tE];omega)))
             · by_cases h2 : t.1<3*n
               · have ⟨a,b,g⟩ : (q8 Yq t).1.1.1.1=3*n-1 - t.1+1 ∧
                     (q8 Yq t).1.1.2.1.1=n∧(q8 Yq t).1.1.2.2.1=2:=by
                   dsimp only[q8];rw[dif_neg h0,dif_neg h1,dif_pos h2];exact ⟨rfl,rfl,rfl⟩
                 rw[a,b,g] at hm;rw[if_neg (by omega : j.1≠0)]
                 exact A_ (qp.mpr (f_ (by dsimp only[tN];omega)))
               · have ⟨a,b,g⟩ : (q8 Yq t).1.1.1.1=0∧(q8 Yq t).1.1.2.1.1=4*n-1 - t.1+1 ∧
                     (q8 Yq t).1.1.2.2.1=3:=by
                   dsimp only[q8];rw[dif_neg h0,dif_neg h1,dif_neg h2];exact ⟨rfl,rfl,rfl⟩
                 rw[a,b,g] at hm;rw[if_pos (by omega : i.1=0)]
                 exact B_ (qp.mpr (f_ (by dsimp only[tW];omega)))
         refine (card_le_card wr).trans ?_
         refine (card_union_le _ _).trans ?_
         split_ifs<;>rw[Finset.card_singleton,Finset.card_singleton]
   set D:=u_ fun t : xp n=>qA (q8 Yq t).1 ∈ W_ n f
   have yw : (q6 Yq (R_ n f M):ℤ) - (q6 Yq M:ℤ) =
       ∑ t ∈ D,((qN Yq (R_ n f M) t:ℤ) - (qN Yq M t:ℤ)):=by
     simp only[q6,Nat.cast_sum,← qd];refine (sum_subset (subset_univ D) fun t _ CA=>?_).symm
     simp only[D,xx] at CA;rw[XH t CA,sub_self]
   rw[yw];have Z9 : |∑ t ∈ D,((qN Yq (R_ n f M) t:ℤ) - (qN Yq M t:ℤ))| ≤ (2:ℤ):=by
     calc _ ≤ ∑ t ∈ D,|(qN Yq (R_ n f M) t : ℤ) - (qN Yq M t : ℤ)| :=
           qr _ _
       _ ≤ ∑ _ ∈ D,(1 : ℤ):=L_ fun t _ => by
           have:=jY Yq (R_ n f M) t
           have:=jY Yq M t
           rw[abs_le];omega
       _ = (D.card : ℤ):=by simp only[xy,mul_one]
       _ ≤ 2:=by exact_mod_cast j6
   rw[abs_le] at Z9;omega
 · rw[show R_ n f M=M from if_neg UB,sub_self];omega
private def qQ {n : ℕ} (c : qB n) : Bool :=
 (1 ≤ c.1.1.1) && (c.1.1.1 + 1 ≤ n) && (1 ≤ c.1.2.1.1) && (c.1.2.1.1 + 1 ≤ n)
private lemma q7 {n : ℕ} (c : qB n) : qQ c = true ↔
 1 ≤ c.1.1.1 ∧ c.1.1.1 + 1 ≤ n ∧ 1 ≤ c.1.2.1.1 ∧ c.1.2.1.1 + 1 ≤ n := by
 simp[qQ,and_assoc]
private abbrev qD (n : ℕ) : Type := {b : qR n // qQ b.1 = true}
private abbrev kX (n : ℕ) : Type := {w : xC n // qQ w.1 = true}
private abbrev q2 (n : ℕ) : Type := {b : qR n // qQ b.1 = false}
private abbrev zN (n : ℕ) : Type := {w : xC n // qQ w.1 = false}
private def j8 (n : ℕ) : qD n ⊕ q2 n ≃ qR n where
 toFun | inl b => b.1 | inr b => b.1
 invFun b := if h : qQ b.1 = true then inl ⟨b, h⟩
  else inr ⟨b,e_ h⟩
 left_inv x:=by rcases x with ⟨b,h⟩|⟨b,h⟩<;>simp[h]
 right_inv b:=by by_cases h : qQ b.1=true<;>simp[h]
private def j9 (n : ℕ) : kX n ⊕ zN n ≃ xC n where
 toFun | inl w => w.1 | inr w => w.1
 invFun w := if h : qQ w.1 = true then inl ⟨w, h⟩
  else inr ⟨w,e_ h⟩
 left_inv x:=by rcases x with ⟨w,h⟩|⟨w,h⟩<;>simp[h]
 right_inv w:=by by_cases h : qQ w.1=true<;>simp[h]
private def zE (d : Fin 4) : Fin 4 :=
 if d.1 = 0 then 1 else if d.1 = 1 then 0 else if d.1 = 2 then 3 else 2
private lemma kN (d : Fin 4) : zE (zE d) = d := by
 fin_cases d<;>rfl
private lemma kk (d : Fin 4) : (zE d).1 % 2 = 1 - d.1 % 2 := by
 fin_cases d<;>rfl
private lemma kl (d : Fin 4) : (zE d).1 =
 if d.1 = 0 then 1 else if d.1 = 1 then 0 else if d.1 = 2 then 3 else 2 := by
 fin_cases d<;>rfl
private def qK (n : ℕ) : qD n ≃ kX n where
 toFun b := have hi := (q7 b.1.1).mp b.2
  ⟨⟨⟨(b.1.1.1.1,b.1.1.1.2.1,zE b.1.1.1.2.2),by dsimp;omega⟩,by
    have:=b.1.2;have:=kk b.1.1.1.2.2;dsimp[Q_] at *;omega⟩,
   (q7 _).mpr hi⟩
 invFun w:=have hi:=(q7 w.1.1).mp w.2
  ⟨⟨⟨(w.1.1.1.1,w.1.1.1.2.1,zE w.1.1.1.2.2),by dsimp;omega⟩,by
    have:=w.1.2;have:=kk w.1.1.1.2.2;dsimp[Q_] at *;omega⟩,
   (q7 _).mpr hi⟩
 left_inv _:=s_ (s_ (s_
  (p_ rfl (p_ rfl (kN _)))))
 right_inv _:=s_ (s_ (s_
  (p_ rfl (p_ rfl (kN _)))))
private def km (n : ℕ) (WY : Bool) (u v d : ℕ) : ℕ × ℕ × ℕ :=
 if 1 ≤ u ∧ u + 1 ≤ n ∧ 1 ≤ v ∧ v + 1 ≤ n then
  (u,v,if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 3 else 2)
 else if v = 0 then
  if d = 0 then (if ((u % 2 == 0) == WY) then (u + 1,0,2) else (u,0,1))
  else if d = 2 then (if (((u - 1) % 2 == 0) == WY) then (u - 1,0,0) else (u,0,1))
  else if u = 0 ∧ ((0 % 2 == 0) == WY) then (0,1,3)
  else if u = n ∧ (((n + 1) % 2 == 0) == WY) then (n,1,3)
  else (u,0,if ((u % 2 == 0) == WY) then 2 else 0)
 else if v = n then
  if d = 0 then (if (((n + 1 + u) % 2 == 0) == WY) then (u + 1,n,2) else (u,n,3))
  else if d = 2 then (if (((n + u) % 2 == 0) == WY) then (u - 1,n,0) else (u,n,3))
  else if u = 0 ∧ (((n - 1) % 2 == 0) == WY) then (0,n - 1,1)
  else if u = n ∧ (((2 * n) % 2 == 0) == WY) then (n,n - 1,1)
  else (u,n,if (((n + 1 + u) % 2 == 0) == WY) then 2 else 0)
 else if u = n then
  if d = 1 then (if (((n + 1 + v) % 2 == 0) == WY) then (n,v + 1,3) else (n,v,2))
  else if d = 3 then (if (((n + v) % 2 == 0) == WY) then (n,v - 1,1) else (n,v,2))
  else (n,v,if (((n + 1 + v) % 2 == 0) == WY) then 3 else 1)
 else
  if d = 1 then (if ((v % 2 == 0) == WY) then (0,v + 1,3) else (0,v,0))
  else if d = 3 then (if (((v - 1) % 2 == 0) == WY) then (0,v - 1,1) else (0,v,0))
  else (0,v,if ((v % 2 == 0) == WY) then 3 else 1)
private lemma ko {n : ℕ} (hn : 1 ≤ n) (WY : Bool) (c : qB n) :
 let r := km n WY c.1.1.1 c.1.2.1.1 c.1.2.2.1
 (r.1 < n + 1 ∧ r.2.1 < n + 1 ∧ r.2.2 < 4 ∧ ¬(r.1 = n ∧ r.2.2 = 0) ∧ ¬(r.2.1 = n ∧ r.2.2 = 1) ∧
  ¬(r.1 = 0 ∧ r.2.2 = 2) ∧ ¬(r.2.1 = 0 ∧ r.2.2 = 3)) ∧
 km n WY r.1 r.2.1 r.2.2 = (c.1.1.1, c.1.2.1.1, c.1.2.2.1) ∧
 ((c.1.1.1 = r.1 ∧ c.1.2.1.1 = r.2.1 ∧
  ((c.1.2.2.1 + 1) % 4 = r.2.2 ∨ (r.2.2 + 1) % 4 = c.1.2.2.1)) ∨
  (c.1.2.1.1 = r.2.1 ∧ ((c.1.2.2.1 = 0 ∧ r.2.2 = 2 ∧ r.1 = c.1.1.1 + 1) ∨
   (r.2.2 = 0 ∧ c.1.2.2.1 = 2 ∧ c.1.1.1 = r.1 + 1))) ∨
  (c.1.1.1 = r.1 ∧ ((c.1.2.2.1 = 1 ∧ r.2.2 = 3 ∧ r.2.1 = c.1.2.1.1 + 1) ∨
   (r.2.2 = 1 ∧ c.1.2.2.1 = 3 ∧ c.1.2.1.1 = r.2.1 + 1)))) ∧
 ((1 ≤ r.1 ∧ r.1 + 1 ≤ n ∧ 1 ≤ r.2.1 ∧ r.2.1 + 1 ≤ n) ↔
  (1 ≤ c.1.1.1 ∧ c.1.1.1 + 1 ≤ n ∧ 1 ≤ c.1.2.1.1 ∧ c.1.2.1.1 + 1 ≤ n)) := by
 rcases c with ⟨⟨⟨u,hu⟩,⟨v,hv⟩,⟨d,hd⟩⟩,hc⟩;dsimp only at hc ⊢
 let pb (a:ℕ):Bool:=(a % 2 == 0) == WY
 have YW : ∀ a b,a % 2≠b % 2 → pb b = !pb a:=fun a b h=>by
  dsimp only[pb];cases WY<;>cases g1 : a % 2 == 0<;>cases g2 : b % 2 == 0 <;>
   simp only[beq_iff_eq,beq_eq_false_iff_ne,ne_eq] at g1 g2<;>first | rfl | omega
 have Wh : ∀ a b,a % 2=b % 2 → pb b=pb a:=fun a b h=>by dsimp only[pb];rw[h]
 have bF : ∀ {a b},pb a=true → a % 2≠b % 2 → pb b=false :=
  fun h e=>by rw[YW _ _ e,h];rfl
 have bT : ∀ {a b},pb a=false → a % 2≠b % 2 → pb b=true :=
  fun h e=>by rw[YW _ _ e,h];rfl
 have wq : ∀ {a b c x y z : ℕ},a=x → b=y → c=z → (a,b,c)=(x,y,z) :=
  fun e1 e2 e3=>by rw[e1,e2,e3]
 have At : ∀ {x y : ℕ},x=0∨x=n∨y=0∨y=n →
  ¬(1 ≤ x∧x+1 ≤ n∧1 ≤ y∧y+1 ≤ n):=fun h=>by omega
 change (fun r:ℕ × ℕ × ℕ => (r.1 < n+1∧r.2.1 < n+1∧r.2.2<4 ∧
  ¬(r.1=n∧r.2.2=0) ∧ ¬(r.2.1=n∧r.2.2=1) ∧
  ¬(r.1=0∧r.2.2=2) ∧ ¬(r.2.1=0∧r.2.2=3)) ∧
  km n WY r.1 r.2.1 r.2.2=(u,v,d)∧_∧_) (km n WY u v d)
 by_cases g0 : 1 ≤ u∧u+1 ≤ n∧1 ≤ v∧v+1 ≤ n
 · have hr : ∀ d',km n WY u v d' =
       (u,v,if d' = 0 then 1 else if d' = 1 then 0 else if d' = 2 then 3 else 2) :=
     fun _=>by unfold km;exact if_pos g0
   rcases (zb d (by omega)) with rfl|rfl|rfl|rfl <;>
     (rw[hr];exact ⟨⟨hu,hv,by norm_num;omega⟩,hr _, A_ ⟨rfl,rfl,by norm_num⟩,Iff.rfl⟩)
 let ww (x y z:ℕ):Prop:=(u=x∧v=y∧((d+1) % 4=z∨(z+1) % 4=d)) ∨
  (v=y∧((d=0∧z=2∧x=u+1)∨(z=0∧d=2∧u=x+1))) ∨
  (u=x∧((d=1∧z=3∧y=v+1)∨(z=1∧d=3∧v=y+1)))
 let okP (r:ℕ × ℕ × ℕ):Prop:=(r.1 < n+1∧r.2.1 < n+1∧r.2.2<4 ∧
  ¬(r.1=n∧r.2.2=0) ∧ ¬(r.2.1=n∧r.2.2=1) ∧
  ¬(r.1=0∧r.2.2=2) ∧ ¬(r.2.1=0∧r.2.2=3)) ∧
  km n WY r.1 r.2.1 r.2.2=(u,v,d)∧ww r.1 r.2.1 r.2.2 ∧
  ((1 ≤ r.1∧r.1+1 ≤ n∧1 ≤ r.2.1∧r.2.1+1 ≤ n) ↔ (1 ≤ u∧u+1 ≤ n∧1 ≤ v∧v+1 ≤ n))
 change okP (km n WY u v d);have go : ∀ {x y z : ℕ},x=0∨x=n∨y=0∨y=n →
  (x < n+1∧y < n+1∧z<4 ∧
   ¬(x=n∧z=0) ∧ ¬(y=n∧z=1) ∧ ¬(x=0∧z=2) ∧ ¬(y=0∧z=3)) →
  km n WY x y z=(u,v,d) → ww x y z → okP (x,y,z) :=
  fun hb h1 h2 h3=>⟨h1,h2,h3,⟨fun g=>(At hb g).elim,fun g=>(g0 g).elim⟩⟩
 have rS : ∀ x z,km n WY x 0 z =
  if z=0 then (if pb x then (x+1,0,2) else (x,0,1))
  else if z=2 then (if pb (x-1) then (x-1,0,0) else (x,0,1))
  else if x=0∧pb 0 then (0,1,3) else if x=n∧pb (n+1) then (n,1,3)
  else (x,0,if pb x then 2 else 0):=fun x z=>by
  unfold km;rw[if_neg (by omega),if_pos rfl]
 have rN : ∀ x z,km n WY x n z =
  if z=0 then (if pb (n+1+x) then (x+1,n,2) else (x,n,3))
  else if z=2 then (if pb (n+x) then (x-1,n,0) else (x,n,3))
  else if x=0∧pb (n-1) then (0,n-1,1) else if x=n∧pb (2*n) then (n,n-1,1)
  else (x,n,if pb (n+1+x) then 2 else 0):=fun x z=>by
  unfold km;rw[if_neg (by omega),if_neg (by omega),if_pos rfl]
 have rE : ∀ y z,1 ≤ y → y < n → km n WY n y z =
  if z=1 then (if pb (n+1+y) then (n,y+1,3) else (n,y,2))
  else if z=3 then (if pb (n+y) then (n,y-1,1) else (n,y,2))
  else (n,y,if pb (n+1+y) then 3 else 1):=fun y z _ _=>by
  unfold km;rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
 have rW : ∀ y z,1 ≤ y → y < n → km n WY 0 y z =
  if z=1 then (if pb y then (0,y+1,3) else (0,y,0))
  else if z=3 then (if pb (y-1) then (0,y-1,1) else (0,y,0))
  else (0,y,if pb y then 3 else 1):=fun y z _ _=>by
  unfold km;rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
 unfold km;rw[if_neg g0];by_cases AS : v=0
 · rw[if_pos AS];rcases (by omega : d=0∨d=2∨d=1) with rfl|rfl|rfl
   · simp only[↓reduceIte];cases g : pb u<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rS,if_neg (by omega),if_neg (by omega),
           if_neg fun h=>by rw[h.1] at g;exact false_ne_true (g.symm.trans h.2),
           if_neg (by omega),if_neg (b_ g)]
       exact wq rfl AS.symm rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rS,if_neg (by omega),if_pos rfl,
           if_pos (by rwa [Nat.add_sub_cancel])];exact wq (by omega) AS.symm rfl
   · simp only[show (2:ℕ)≠0 by omega,↓reduceIte];cases g : pb (u-1) <;>
       [rw[if_neg (b_ g)];rw[if_pos g]]
     · have gt:=bT g (by omega : (u-1) % 2≠u % 2)
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rS,if_neg (by omega),if_neg (by omega), if_neg (by omega),if_neg fun h=>by
             have:=bF gt (by omega : u % 2≠(n+1) % 2)
             exact false_ne_true (this.symm.trans h.2),
           if_pos gt];exact wq rfl AS.symm rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rS,if_pos rfl,if_pos g];exact wq (by omega) AS.symm rfl
   · simp only[show (1:ℕ)≠0 by omega,show (1:ℕ)≠2 by omega,↓reduceIte]
     by_cases c1 : u=0∧pb 0=true
     · rw[if_pos c1];refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       unfold km;rw[if_neg (by omega),if_neg (by omega)];by_cases C7 : 1=n
       · rw[if_pos C7,if_neg (by omega),if_neg (by omega),
             if_pos ⟨rfl,by have:=c1.2;rwa [show n - 1=0 by omega]⟩]
         exact wq c1.1.symm (by omega) rfl
       · rw[if_neg C7,if_neg (by omega),if_neg (by omega),if_pos rfl,if_pos c1.2]
         exact wq c1.1.symm AS.symm rfl
     rw[if_neg c1];by_cases c2 : u=n∧pb (n+1)=true
     · rw[if_pos c2];refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       unfold km;rw[if_neg (by omega),if_neg (by omega)];by_cases C7 : 1=n
       · rw[if_pos C7,if_neg (by omega),if_neg (by omega),if_neg (by omega),
             if_pos ⟨rfl,(Wh (n+1) (2*n) (by omega)).trans c2.2⟩]
         exact wq c2.1.symm (by omega) rfl
       · rw[if_neg C7,if_pos rfl,if_neg (by omega),if_pos rfl,if_pos c2.2]
         exact wq c2.1.symm AS.symm rfl
     rw[if_neg c2];cases g : pb u<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · have : u≠n:=fun e=>c2 ⟨e,bT g (by omega)⟩
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rS,if_pos rfl,if_neg (b_ g)];exact wq rfl AS.symm rfl
     · have : u≠0:=fun e=>c1 ⟨e,e▸g⟩
       have gf:=bF g (by omega : u % 2≠(u-1) % 2)
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rS,if_neg (by omega),if_pos rfl,if_neg (b_ gf)];exact wq rfl AS.symm rfl
 rw[if_neg AS];by_cases BY : v=n
 · rw[if_pos BY];rcases (by omega : d=0∨d=2∨d=3) with rfl|rfl|rfl
   · simp only[↓reduceIte];cases g : pb (n+1+u)<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rN,if_neg (by omega), if_neg (by omega),if_neg fun h=>by
             have:=Wh (n+1+u) (n-1) (by omega)
             exact false_ne_true (g.symm.trans (this.symm.trans h.2)),
           if_neg (by omega),if_neg (b_ g)];exact wq rfl BY.symm rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       have g' : pb (n+(u+1))=true:=(Wh (n+1+u) _ (by omega)).trans g
       rw[rN,if_neg (by omega), if_pos rfl,if_pos g'];exact wq (by omega) BY.symm rfl
   · simp only[show (2:ℕ)≠0 by omega,↓reduceIte];cases g : pb (n+u) <;>
       [rw[if_neg (b_ g)];rw[if_pos g]]
     · have gt:=bT g (by omega : (n+u) % 2≠(n+1+u) % 2)
       have ne2 : pb (2*n)=true → u≠n:=fun e UI=>by
         have:=bF gt (by omega : (n+1+u) % 2≠(2*n) % 2);rw[e] at this;cases this
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rN,if_neg (by omega),
           if_neg (by omega),if_neg (by omega),if_neg fun h=>ne2 h.2 h.1,if_pos gt]
       exact wq rfl BY.symm rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       have g' : pb (n+1+(u-1))=true:=(Wh (n+u) _ (by omega)).trans g
       rw[rN,if_pos rfl,if_pos g'];exact wq (by omega) BY.symm rfl
   · simp only[show (3:ℕ)≠0 by omega,show (3:ℕ)≠2 by omega,↓reduceIte]
     by_cases c1 : u=0∧pb (n-1)=true
     · rw[if_pos c1];refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       unfold km;rw[if_neg (by omega)];by_cases BD : n - 1=0
       · rw[if_pos BD,if_neg (by omega),if_neg (by omega),
             if_pos ⟨rfl,by have:=c1.2;rwa [BD] at this⟩]
         exact wq c1.1.symm (by omega) rfl
       · rw[if_neg BD,if_neg (by omega),if_neg (by omega),if_pos rfl,if_pos c1.2]
         exact wq c1.1.symm (by omega) rfl
     rw[if_neg c1];by_cases c2 : u=n∧pb (2*n)=true
     · rw[if_pos c2];refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       have Y2 : pb (n+1+(n-1))=true:=(Wh (2*n) _ (by omega)).trans c2.2
       unfold km;rw[if_neg (by omega)];by_cases BD : n - 1=0
       · rw[if_pos BD,if_neg (by omega),if_neg (by omega),if_neg (by omega),
             if_pos ⟨rfl,by rwa [BD,add_zero] at Y2⟩];exact wq c2.1.symm (by omega) rfl
       · rw[if_neg BD,if_neg (by omega),if_pos rfl,if_pos rfl,if_pos Y2]
         exact wq c2.1.symm (by omega) rfl
     rw[if_neg c2];cases g : pb (n+1+u)<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · have : u≠n:=fun e=>c2 ⟨e,bT g (by omega)⟩
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rN,if_pos rfl,if_neg (b_ g)];exact wq rfl BY.symm rfl
     · have : u≠0:=fun e=>c1 ⟨e,(Wh (n+1+u) (n-1) (by omega)).trans g⟩
       have gf:=bF g (by omega : (n+1+u) % 2≠(n+u) % 2)
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rN,if_neg (by omega), if_pos rfl,if_neg (b_ gf)];exact wq rfl BY.symm rfl
 rw[if_neg BY];by_cases UW : u=n
 · rw[if_pos UW];rcases (by omega : d=1∨d=3∨d=2) with rfl|rfl|rfl
   · simp only[↓reduceIte];cases g : pb (n+1+v)<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rE _ _ (by omega) (by omega), if_neg (by omega),if_neg (by omega),if_neg (b_ g)]
       exact wq UW.symm rfl rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       have g' : pb (n+(v+1))=true:=(Wh (n+1+v) _ (by omega)).trans g
       unfold km;rw[if_neg (by omega),if_neg (by omega)];by_cases Ao : v+1=n
       · have g2n : pb (2*n)=true:=(Wh (n+(v+1)) _ (by omega)).trans g'
         rw[if_pos Ao,if_neg (by omega),if_neg (by omega),if_neg (by omega),
             if_pos ⟨rfl,g2n⟩];exact wq UW.symm (by omega) rfl
       · rw[if_neg Ao,if_pos rfl,if_neg (by omega),if_pos rfl,if_pos g']
         exact wq UW.symm (by omega) rfl
   · simp only[show (3:ℕ)≠1 by omega,↓reduceIte];cases g : pb (n+v) <;>
       [rw[if_neg (b_ g)];rw[if_pos g]]
     · have gt:=bT g (by omega : (n+v) % 2≠(n+1+v) % 2)
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rE _ _ (by omega) (by omega),
           if_neg (by omega),if_neg (by omega),if_pos gt];exact wq UW.symm rfl rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       have g' : pb (n+1+(v-1))=true:=(Wh (n+v) _ (by omega)).trans g
       unfold km;rw[if_neg (by omega)];by_cases Uu : v - 1=0
       · rw[if_pos Uu,if_neg (by omega),if_neg (by omega),if_neg (by omega),
             if_pos ⟨rfl,by rwa [Uu,add_zero] at g'⟩];exact wq UW.symm (by omega) rfl
       · rw[if_neg Uu,if_neg (by omega),if_pos rfl,if_pos rfl,if_pos g']
         exact wq UW.symm (by omega) rfl
   · simp only[show (2:ℕ)≠1 by omega,show (2:ℕ)≠3 by omega,↓reduceIte]
     cases g : pb (n+1+v)<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rE _ _ (by omega) (by omega), if_pos rfl,if_neg (b_ g)];exact wq UW.symm rfl rfl
     · have gf:=bF g (by omega : (n+1+v) % 2≠(n+v) % 2)
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rE _ _ (by omega) (by omega),
           if_neg (by omega),if_pos rfl,if_neg (b_ gf)];exact wq UW.symm rfl rfl
 · have UL : u=0:=by omega
   rw[if_neg UW];rcases (by omega : d=1∨d=3∨d=0) with rfl|rfl|rfl
   · simp only[↓reduceIte];cases g : pb v<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rW _ _ (by omega) (by omega), if_neg (by omega),if_neg (by omega),if_neg (b_ g)]
       exact wq UL.symm rfl rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       unfold km;rw[if_neg (by omega),if_neg (by omega)];by_cases Ao : v+1=n
       · have Y2 : pb (n-1)=true:=by rwa [show n - 1=v by omega]
         rw[if_pos Ao,if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,Y2⟩]
         exact wq UL.symm (by omega) rfl
       · rw[if_neg Ao,if_neg (by omega),if_neg (by omega),if_pos rfl,
             if_pos (by rwa [Nat.add_sub_cancel])];exact wq UL.symm (by omega) rfl
   · simp only[show (3:ℕ)≠1 by omega,↓reduceIte];cases g : pb (v-1) <;>
       [rw[if_neg (b_ g)];rw[if_pos g]]
     · have gt:=bT g (by omega : (v-1) % 2≠v % 2)
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rW _ _ (by omega) (by omega),
           if_neg (by omega),if_neg (by omega),if_pos gt];exact wq UL.symm rfl rfl
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       unfold km;rw[if_neg (by omega)];by_cases Uu : v - 1=0
       · rw[if_pos Uu,if_neg (by omega),if_neg (by omega), if_pos ⟨rfl,by rwa [Uu] at g⟩]
         exact wq UL.symm (by omega) rfl
       · rw[if_neg Uu,if_neg (by omega),if_neg (by omega),if_pos rfl,if_pos g]
         exact wq UL.symm (by omega) rfl
   · simp only[show (0:ℕ)≠1 by omega,show (0:ℕ)≠3 by omega,↓reduceIte]
     cases g : pb v<;>[rw[if_neg (b_ g)];rw[if_pos g]]
     · refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rW _ _ (by omega) (by omega), if_pos rfl,if_neg (b_ g)];exact wq UL.symm rfl rfl
     · have gf:=bF g (by omega : v % 2≠(v-1) % 2)
       refine go (by omega) (by omega) ?_ (by dsimp only[ww];omega)
       rw[rW _ _ (by omega) (by omega),
           if_neg (by omega),if_pos rfl,if_neg (b_ gf)];exact wq UL.symm rfl rfl
private def qL {n : ℕ} (hn : 1 ≤ n) (WY : Bool) (c : qB n) : qB n :=
 let r:=km n WY c.1.1.1 c.1.2.1.1 c.1.2.2.1;have h:=(ko hn WY c).1
 ⟨(⟨r.1,h.1⟩,⟨r.2.1,h.2.1⟩,⟨r.2.2,h.2.2.1⟩),h.2.2.2⟩
private lemma zX {n : ℕ} (hn : 1 ≤ n) (WY : Bool) (c : qB n) : qL hn WY (qL hn WY c) = c ∧
 qI c (qL hn WY c) ∧ qQ (qL hn WY c) = qQ c := by
 obtain ⟨_,yl,wp,K5⟩:=ko hn WY c;refine ⟨s_ (p_ (f_ (c_ fst yl))
  (p_ (f_ (c_ (fst ∘ snd) yl))
   (f_ (c_ (snd ∘ snd) yl)))),?_,
  Bool.eq_iff_iff.mpr ((q7 _).trans (K5.trans (q7 c).symm))⟩
 rcases wp with ⟨a,b,d⟩|⟨b,d⟩|⟨a,d⟩
 · exact A_ ⟨f_ a,f_ b,d⟩
 · exact B_ (A_ ⟨f_ b,d⟩)
 · exact B_ (B_ ⟨f_ a,d⟩)
private noncomputable def x6 {n : ℕ} (hn : 1 ≤ n) (WY : Bool) : D_ n := kA n
 { toFun:=fun b=>⟨qL hn WY b.1,by
     have:=zA (zX hn WY b.1).2.1;have:=b.2;omega⟩
   invFun:=fun w=>⟨qL hn WY w.1,by
     have:=zA (zX hn WY w.1).2.1;have:=w.2;omega⟩
   left_inv:=fun b=>s_ (zX hn WY b.1).1
   right_inv:=fun w=>s_ (zX hn WY w.1).1 }
 (fun b=>(zX hn WY b.1).2.1)
private lemma k0 {n : ℕ} (hn : 1 ≤ n) (WY : Bool) (a b : qB n) : s(qA a, qA b) ∈ (x6 hn WY).1 ↔
 qL hn WY a = b := by
 have Af : ∀ (x : qR n) (y : xC n), s(qA x.1,qA y.1) ∈ (x6 hn WY).1 ↔
  qL hn WY x.1=y.1:=fun x y=>by
  have h:=(xQ (x6 hn WY) x y).symm;dsimp only[x6] at h;rwa [jO,Subtype.ext_iff] at h
 have pa : Q_ a<2:=k_ _ (by omega)
 have pb : Q_ b<2:=k_ _ (by omega)
 by_cases Ys : Q_ a≠Q_ b
 · by_cases ha : Q_ a=0
   · exact Af ⟨a,ha⟩ ⟨b,by omega⟩
   · rw[xg];refine (Af ⟨b,by omega⟩ ⟨a,by omega⟩).trans ?_
     dsimp only;exact ⟨fun h=>by rw[← h,(zX hn WY b).1], fun h=>by rw[← h,(zX hn WY a).1]⟩
 · refine ⟨fun hm=>False.elim (Ys ?_),fun he=>False.elim (Ys ?_)⟩
   · obtain ⟨u,v,UJ,Yu⟩:=(x6 hn WY).2.1 _ hm
     have : qI a b:=(xP a b).mp (by
       rcases eq_iff.mp Yu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exacts [UJ,(G_ n).adj_symm UJ])
     have:=zA this;omega
   · subst he;have:=zA (zX hn WY a).2.1;omega
private lemma kp {n : ℕ} (hn : 1 ≤ n) (WY : Bool) (t : xp n) :
 qN hn (x6 hn WY).1 t = if WY then 0 else 1 := by
 have ht:=t.2;have V2 : ∀ a b : qB n,qL hn WY a=b ↔
  km n WY a.1.1.1 a.1.2.1.1 a.1.2.2.1=(b.1.1.1,b.1.2.1.1,b.1.2.2.1) :=
  fun a b=>⟨fun h=>by rw[← h];rfl,fun h=>s_ (p_
    (f_ (c_ fst h)) (p_ (f_ (c_ (fst ∘ snd) h))
      (f_ (c_ (snd ∘ snd) h))))⟩
 have ws : xF hn t ∈ (x6 hn WY).1 ↔ zO t=WY:=by
  dsimp only[xF];rw[k0,V2]
  have eb : ∀ p q:Bool,p=q ↔ (p == q)=true:=fun _ _=>beq_iff_eq.symm
  have AO : ∀ (b:Bool) {x y z:ℕ × ℕ × ℕ},x=z → y≠z →
   ((if b=true then x else y)=z ↔ b=true):=by
   rintro (_ | _) _ _ _ rfl hy<;>simp only[qa,↓reduceIte,hy]
  dsimp only[q8,zO];split_ifs with h0 h1 h2 <;>
   (rw[eb];unfold km;dsimp only[val_zero,val_one,val_two,za])
  · rw[if_neg (by omega),if_pos rfl,if_pos rfl]
    exact AO _ rfl fun g=>by cases c_ (fun p=>p.2.2) g
  · rw[if_neg (by omega)]
    by_cases g0 : t.1 - n=0
    · have e0 : ((n+1) % 2 == 0)=((t.1+1) % 2 == 0):=by simp only[beq_eq_beq];omega
      rw[if_pos g0,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      simp only[e0,true_and,g0];exact AO _ rfl fun g=>by cases c_ (fun p=>p.2.1) g
    · have e1 : ((n+1+(t.1-n)) % 2 == 0)=((t.1+1) % 2 == 0):=by
        simp only[beq_eq_beq];omega
      rw[if_neg g0,if_neg (by omega),if_pos rfl,if_pos rfl,e1]
      exact AO _ rfl fun g=>by cases c_ (fun p=>p.2.2) g
  · have e2 : ((n+(3*n-1 - t.1+1)) % 2 == 0)=(t.1 % 2 == 0):=by
      simp only[beq_eq_beq];omega
    rw[if_neg (by omega),if_neg (by omega),if_pos rfl,if_neg (by omega),if_pos rfl,e2]
    exact AO _ rfl fun g=>by cases c_ (fun p=>p.2.2) g
  · rw[if_neg (by omega),if_neg (by omega)]
    by_cases gn : 4*n-1 - t.1+1=n
    · have e3 : ((n-1) % 2 == 0)=((t.1+1) % 2 == 0):=by simp only[beq_eq_beq];omega
      rw[if_pos gn,if_neg (by omega),if_neg (by omega)]
      have E5 : 4*n-1 - t.1=n - 1:=by omega
      have GH : ¬(0=n):=by omega
      simp only[e3,true_and,GH,false_and,↓reduceIte,E5]
      exact AO _ rfl fun g=>by have : n=n - 1:=c_ (fun p=>p.2.1) g;omega
    · have e3 : ((4*n-1 - t.1) % 2 == 0)=((t.1+1) % 2 == 0):=by
        simp only[beq_eq_beq];omega
      rw[if_neg gn,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      simp only[Nat.add_sub_cancel,e3];exact AO _ rfl fun g=>by cases c_ (fun p=>p.2.2) g
 dsimp only[qN];by_cases hm : xF hn t ∈ (x6 hn WY).1
 · rw[if_pos hm,ws.mp hm];cases WY<;>rfl
 · rw[if_neg hm];have CM:=mt ws.mpr hm
   cases WY<;>cases g : zO t<;>first | rfl | exact (CM g).elim
private lemma kq {n : ℕ} (hn : 1 ≤ n) :
 q6 hn (x6 hn true).1 = 0 := by
 simp[q6,kp]
private lemma kr {n : ℕ} (hn : 1 ≤ n) :
 q6 hn (x6 hn false).1 = 4 * n := by
 simp[q6,kp]
private def q3 {n : ℕ} (hn : 3 ≤ n) (k : xn n) : qB n :=
 let s:=n - 1
 if h0 : k.1 < s then ⟨(⟨k.1 + 1,by omega⟩,⟨0,by omega⟩,1),by dsimp;omega⟩
 else if h1 : k.1 < 2 * s then ⟨(⟨n,by omega⟩,⟨k.1 - s + 1,by omega⟩,2),by dsimp;omega⟩
 else if h2 : k.1 < 3 * s then ⟨(⟨3 * s - k.1,by omega⟩,⟨n,by omega⟩,3),by dsimp;omega⟩
 else ⟨(⟨0,by omega⟩,⟨4 * s - k.1,by omega⟩,0),by dsimp;omega⟩
private def q1 {n : ℕ} (hn : 3 ≤ n) (k : xn n) : qB n :=
 let s:=n - 1
 if h0 : k.1 < s then ⟨(⟨k.1 + 1,by omega⟩,⟨1,by omega⟩,3),by dsimp;omega⟩
 else if h1 : k.1 < 2 * s then ⟨(⟨n - 1,by omega⟩,⟨k.1 - s + 1,by omega⟩,0),by dsimp;omega⟩
 else if h2 : k.1 < 3 * s then ⟨(⟨3 * s - k.1,by omega⟩,⟨n - 1,by omega⟩,1),by dsimp;omega⟩
 else ⟨(⟨1,by omega⟩,⟨4 * s - k.1,by omega⟩,2),by dsimp;omega⟩
private lemma xK {n : ℕ} (hn : 3 ≤ n) (k : xn n) : Q_ (q3 hn k) = k.1 % 2 ∧ qQ (q3 hn k) = false ∧
 qQ (q1 hn k) = true ∧ qI (q3 hn k) (q1 hn k) ∧ qF (q3 hn k) (q1 hn k) = 1 := by
 have hk:=k.2;have Xd : ∀ {a b : qB n},qI a b → a.1.1≠b.1.1∨a.1.2.1≠b.1.2.1 →
  qI a b∧qF a b=1:=fun h Ys=>by
  refine ⟨h,?_⟩;dsimp only[qF]
  rw[if_neg (fun g=>Ys.elim (fun f=>f g.1) (fun f=>f g.2.1)),if_pos h]
 have At : ∀ {a : qB n},¬(1 ≤ a.1.1.1∧a.1.1.1+1 ≤ n∧1 ≤ a.1.2.1.1∧a.1.2.1.1+1 ≤ n) →
  qQ a=false:=fun h=>e_ fun g=>h ((q7 _).mp g)
 dsimp only[qB,q3,q1];split_ifs with h0 h1 h2 <;>
  refine ⟨by dsimp[Q_,za];omega,At (by dsimp;omega), (q7 _).mpr (by dsimp;omega),Xd
      (by first
        | exact B_ (B_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩)
        | exact B_ (A_ ⟨rfl,B_ ⟨rfl,rfl,by dsimp;omega⟩⟩)
        | exact B_ (B_ ⟨rfl,B_ ⟨rfl,rfl,by dsimp;omega⟩⟩)
        | exact B_ (A_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩))
      (by simp only[ne_eq,ext_iff];omega)⟩
private lemma kH {n : ℕ} (hn : 3 ≤ n) : Injective (q3 hn) := by
 intro WE WF h;have hu:=c_ (fun c : qB n=>c.1.1.1) h;have hv:=c_ (fun c : qB n=>c.1.2.1.1) h
 have hd:=c_ (fun c : qB n=>c.1.2.2.1) h;apply f_
 have:=WE.2;have:=WF.2
 have AX : ∀ k : xn n,(q3 hn k).1.2.2.1 =
  if k.1 < n-1 then 1 else if k.1<2*(n-1) then 2
  else if k.1<3*(n-1) then 3 else 0:=fun k=>by
  dsimp only[qB,q3];split_ifs<;>rfl
 have Dx:=(AX WE).symm.trans ((c_ (fun c : qB n=>c.1.2.2.1) h).trans (AX WF));clear hd AX
 have BT : ∀ k : xn n,(q3 hn k).1.1.1 =
  if k.1 < n-1 then k.1+1 else if k.1<2*(n-1) then n
  else if k.1<3*(n-1) then 3*(n-1) - k.1 else 0:=fun k=>by
  dsimp only[qB,q3];split_ifs<;>rfl
 have BQ : ∀ k : xn n,(q3 hn k).1.2.1.1 =
  if k.1 < n-1 then 0 else if k.1<2*(n-1) then k.1 - (n-1)+1
  else if k.1<3*(n-1) then n else 4*(n-1) - k.1:=fun k=>by
  dsimp only[qB,q3];split_ifs<;>rfl
 rw[BT WE,BT WF] at hu;rw[BQ WE,BQ WF] at hv
 have e1 : WE.1 < n-1 ↔ WF.1 < n - 1:=by split_ifs at Dx<;>omega
 have e2 : WE.1<2*(n-1) ↔ WF.1<2*(n-1):=by split_ifs at Dx<;>omega
 have e3 : WE.1<3*(n-1) ↔ WF.1<3*(n-1):=by split_ifs at Dx<;>omega
 simp only[← e1,← e2,← e3] at hu hv;split_ifs at hu hv<;>omega
private lemma jE {n : ℕ} (hn : 3 ≤ n) (a b : qB n) (ha : qQ a = false) (hb : qQ b = true) :
 qI a b ↔ ∃ k : xn n, a = q3 hn k ∧ b = q1 hn k := by
 refine ⟨fun wp=>?_,?_⟩
 · have Cn : ¬(1 ≤ a.1.1.1∧a.1.1.1+1 ≤ n∧1 ≤ a.1.2.1.1∧a.1.2.1.1+1 ≤ n) :=
     mt (q7 a).mpr (by simp[ha])
   have UK:=(q7 b).mp hb;have Qt : ∀ (x y : qB n),
       x.1.1.1=y.1.1.1 → x.1.2.1.1=y.1.2.1.1 → x.1.2.2.1=y.1.2.2.1 → x=y :=
     fun x y e1 e2 e3=>s_ (p_ (f_ e1) (p_ (f_ e2) (f_ e3)))
   rcases wp with ⟨hu,hv,_⟩|⟨hv,⟨UE,UR,hu⟩|⟨UE,UR,hu⟩⟩ |
       ⟨hu,⟨UE,UR,hv⟩ | ⟨UE,UR,hv⟩⟩
   · exfalso;rw[hu,hv] at Cn;exact Cn UK
   · have:=xw hv;have : a.1.1.1=0:=by omega
     have h1 : ∀ {x y : qB n},x.1.1.1=y.1.1.1∧x.1.2.1.1=y.1.2.1.1 ∧
         x.1.2.2.1=y.1.2.2.1 → x=y:=fun g=>Qt _ _ g.1 g.2.1 g.2.2
     refine ⟨⟨4*(n-1) - b.1.2.1.1,by omega⟩,h1 ?_,h1 ?_⟩ <;>
       (dsimp only[qB,q3,q1]
        rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)];dsimp only[za];omega)
   · have:=xw hv;have:=a.1.1.2;have : a.1.1.1=n:=by omega
     refine ⟨⟨n - 1+(b.1.2.1.1-1),by omega⟩,Qt _ _ ?_ ?_ ?_,Qt _ _ ?_ ?_ ?_⟩
     all_goals dsimp only[qB,q3,q1];rw[dif_neg (by omega),dif_pos (by omega)]
     all_goals dsimp only[za];omega
   · have:=xw hu;have : a.1.2.1.1=0:=by omega
     refine ⟨⟨b.1.1.1-1,by omega⟩,Qt _ _ ?_ ?_ ?_,Qt _ _ ?_ ?_ ?_⟩
     all_goals dsimp only[qB,q3,q1];rw[dif_pos (by omega)];dsimp only[za];omega
   · have:=xw hu;have:=a.1.2.1.2;have : a.1.2.1.1=n:=by omega
     refine ⟨⟨3*(n-1) - b.1.1.1,by omega⟩,Qt _ _ ?_ ?_ ?_,Qt _ _ ?_ ?_ ?_⟩
     all_goals dsimp only[qB,q3,q1];rw[dif_neg (by omega),dif_neg (by omega),
       dif_pos (by omega)];dsimp only[za];omega
 · rintro ⟨k,rfl,rfl⟩;exact (xK hn k).2.2.2.1
private def xM {n : ℕ} (hn : 3 ≤ n) (p : xo n) : q2 n :=
 let k : xn n:=⟨2 * p.1,by omega⟩
 ⟨⟨q3 hn k,by rw[(xK hn k).1];dsimp[k];omega⟩, (xK hn k).2.1⟩
private def xT {n : ℕ} (hn : 3 ≤ n) (q : xo n) : zN n :=
 let k : xn n:=⟨2 * q.1 + 1,by omega⟩
 ⟨⟨q3 hn k,by rw[(xK hn k).1];dsimp[k];omega⟩, (xK hn k).2.1⟩
private def qT {n : ℕ} (hn : 3 ≤ n) (p : xo n) : kX n :=
 let k : xn n:=⟨2 * p.1,by omega⟩
 ⟨⟨q1 hn k,by
  have:=zA (xK hn k).2.2.2.1
  have CR:=(xK hn k).1;have Bn : k.1 = 2 * p.1:=rfl;rw[CR,Bn] at this;
   omega⟩,
  (xK hn k).2.2.1⟩
private def qJ {n : ℕ} (hn : 3 ≤ n) (q : xo n) : qD n :=
 let k : xn n:=⟨2 * q.1 + 1,by omega⟩
 ⟨⟨q1 hn k,by
  have:=zA (xK hn k).2.2.2.1
  have CR:=(xK hn k).1;have Bn : k.1 = 2 * q.1 + 1:=rfl;rw[CR, Bn] at this;omega⟩,
  (xK hn k).2.2.1⟩
private lemma jZ {n : ℕ} (hn : 3 ≤ n) : Injective (xM hn) := fun WI WK h => f_ (by
 have:=xw (kH hn (c_ (fun x : q2 n=>x.1.1) h))
 dsimp at this;omega)
private lemma kI {n : ℕ} (hn : 3 ≤ n) : Injective (xT hn) := fun WM WN h => f_ (by
 have:=xw (kH hn (c_ (fun x : zN n=>x.1.1) h))
 dsimp at this;omega)
private def xI {n : ℕ} (hn : 3 ≤ n) (k : xn n) : xq n := s(qA (q3 hn k),qA (q1 hn k))
private def q5 {n : ℕ} (hn : 3 ≤ n) (M : D_ n) : xt n := u_ fun p => xI hn ⟨2 * p.1,by omega⟩ ∈ M.1
private def xB {n : ℕ} (hn : 3 ≤ n) (M : D_ n) : xt n :=
 u_ fun q => xI hn ⟨2 * q.1 + 1,by omega⟩ ∈ M.1
private def xL {n : ℕ} (hn : 3 ≤ n) (k : xn n) : xp n := ⟨(k.1 / (n - 1)) * n + k.1 % (n - 1),by
 have hq : k.1/(n-1)<4:=q_ (by have:=k.2;omega)
 have hr : k.1 % (n-1) < n - 1:=k_ _ (by omega)
 have : (k.1/(n-1))*n≤3*n:=M_ n (by omega)
 omega⟩
private def q4 {n : ℕ} (hn : 3 ≤ n) (k : xn n) : xp n := ⟨(k.1 / (n - 1)) * n + k.1 % (n - 1) + 1,by
 have hq : k.1/(n-1)<4:=q_ (by have:=k.2;omega)
 have hr : k.1 % (n-1) < n - 1:=k_ _ (by omega)
 have : (k.1/(n-1))*n≤3*n:=M_ n (by omega)
 omega⟩
private lemma kt {n : ℕ} (Yq : 1 ≤ n) (t : xp n) :
 (t.1 < n → (q8 Yq t).1.1.1.1 = t.1 ∧ (q8 Yq t).1.1.2.1.1 = 0 ∧
  (q8 Yq t).1.1.2.2.1 = 0 ∧ (q8 Yq t).2.1.1.1 = t.1 + 1 ∧
  (q8 Yq t).2.1.2.1.1 = 0 ∧ (q8 Yq t).2.1.2.2.1 = 2) ∧
 (n ≤ t.1 → t.1 < 2 * n → (q8 Yq t).1.1.1.1 = n ∧
  (q8 Yq t).1.1.2.1.1 = t.1 - n ∧ (q8 Yq t).1.1.2.2.1 = 1 ∧
  (q8 Yq t).2.1.1.1 = n ∧ (q8 Yq t).2.1.2.1.1 = t.1 - n + 1 ∧ (q8 Yq t).2.1.2.2.1 = 3) ∧
 (2 * n ≤ t.1 → t.1 < 3 * n → (q8 Yq t).1.1.1.1 = 3 * n - 1 - t.1 + 1 ∧
  (q8 Yq t).1.1.2.1.1 = n ∧ (q8 Yq t).1.1.2.2.1 = 2 ∧
  (q8 Yq t).2.1.1.1 = 3 * n - 1 - t.1 ∧ (q8 Yq t).2.1.2.1.1 = n ∧ (q8 Yq t).2.1.2.2.1 = 0) ∧
 (3 * n ≤ t.1 → (q8 Yq t).1.1.1.1 = 0 ∧
  (q8 Yq t).1.1.2.1.1 = 4 * n - 1 - t.1 + 1 ∧ (q8 Yq t).1.1.2.2.1 = 3 ∧
  (q8 Yq t).2.1.1.1 = 0 ∧ (q8 Yq t).2.1.2.1.1 = 4 * n - 1 - t.1 ∧ (q8 Yq t).2.1.2.2.1 = 1) := by
 dsimp only[q8];exact ⟨fun a=>by rw[dif_pos a];exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
   fun _ b=>by rw[dif_neg (by omega),dif_pos b];exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, fun _ b=>by
     rw[dif_neg (by omega),dif_neg (by omega),dif_pos b];exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
   fun _=>by
     rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)];exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
private lemma ku {n : ℕ} (hn : 3 ≤ n) (Yq : 1 ≤ n) (k : xn n) :
 let s := k.1 / (n - 1); let r := k.1 % (n - 1);let e1 := (q8 Yq (xL hn k)).1
 let c1 := (q8 Yq (xL hn k)).2;let c2 := q3 hn k;let c3 := (q8 Yq (q4 hn k)).1
 let e3 := (q8 Yq (q4 hn k)).2;let ci := q1 hn k
 let su := if s = 0 then r + 1 else if s = 1 then n else if s = 2 then n - 1 - r else 0
 let sv := if s = 0 then 0 else if s = 1 then r + 1 else if s = 2 then n else n - 1 - r
 (c1.1.1.1 = su ∧ c1.1.2.1.1 = sv ∧ c1.1.2.2.1 = (s + 2) % 4) ∧
 (c2.1.1.1 = su ∧ c2.1.2.1.1 = sv ∧ c2.1.2.2.1 = (s + 1) % 4) ∧
 (c3.1.1.1 = su ∧ c3.1.2.1.1 = sv ∧ c3.1.2.2.1 = s) ∧
 ((s = 0 → e1.1.1.1 = r ∧ e1.1.2.1.1 = 0 ∧ e1.1.2.2.1 = 0 ∧
  e3.1.1.1 = r + 2 ∧ e3.1.2.1.1 = 0 ∧ e3.1.2.2.1 = 2 ∧
  ci.1.1.1 = r + 1 ∧ ci.1.2.1.1 = 1 ∧ ci.1.2.2.1 = 3) ∧
  (s = 1 → e1.1.1.1 = n ∧ e1.1.2.1.1 = r ∧ e1.1.2.2.1 = 1 ∧
   e3.1.1.1 = n ∧ e3.1.2.1.1 = r + 2 ∧ e3.1.2.2.1 = 3 ∧
   ci.1.1.1 = n - 1 ∧ ci.1.2.1.1 = r + 1 ∧ ci.1.2.2.1 = 0) ∧
  (s = 2 → e1.1.1.1 = n - r ∧ e1.1.2.1.1 = n ∧ e1.1.2.2.1 = 2 ∧
   e3.1.1.1 = n - 2 - r ∧ e3.1.2.1.1 = n ∧ e3.1.2.2.1 = 0 ∧
   ci.1.1.1 = n - 1 - r ∧ ci.1.2.1.1 = n - 1 ∧ ci.1.2.2.1 = 1) ∧
  (s = 3 → e1.1.1.1 = 0 ∧ e1.1.2.1.1 = n - r ∧ e1.1.2.2.1 = 3 ∧
   e3.1.1.1 = 0 ∧ e3.1.2.1.1 = n - 2 - r ∧ e3.1.2.2.1 = 1 ∧
   ci.1.1.1 = 1 ∧ ci.1.2.1.1 = n - 1 - r ∧ ci.1.2.2.1 = 2)) := by
 intro s r e1 c1 c2 c3 e3 ci su sv;have hk:=k.2;have Az : r < n - 1:=k_ k.1 (z_ n (by omega))
 have AU : k.1=s*(n-1)+r:=by
  have:=h_ k.1 (n-1);dsimp[s,r];nlinarith
 have Un : s=0∨s=1∨s=2∨s=3:=by
  have : s<4:=q_ (by linarith);clear_value s;omega
 have hq : k.1/(n-1)=s:=rfl;have hr : k.1 % (n-1)=r:=rfl
 have AY : (xL hn k).1=s*n+r:=rfl
 have Db : (q4 hn k).1=s*n+r+1:=rfl
 have b1:=kt Yq (xL hn k);have b3:=kt Yq (q4 hn k);clear hq hr
 have cc : (c2.1.1.1=su∧c2.1.2.1.1=sv∧c2.1.2.2.1=(s+1) % 4) ∧
  (s=0 → ci.1.1.1=r+1∧ci.1.2.1.1=1∧ci.1.2.2.1=3) ∧
  (s=1 → ci.1.1.1=n - 1∧ci.1.2.1.1=r+1∧ci.1.2.2.1=0) ∧
  (s=2 → ci.1.1.1=n-1 - r∧ci.1.2.1.1=n - 1∧ci.1.2.2.1=1) ∧
  (s=3 → ci.1.1.1=1∧ci.1.2.1.1=n-1 - r∧ci.1.2.2.1=2):=by
  have g2 : c2.1.1.1=(q3 hn k).1.1.1∧c2.1.2.1.1=(q3 hn k).1.2.1.1 ∧
   c2.1.2.2.1=(q3 hn k).1.2.2.1:=⟨rfl,rfl,rfl⟩
  have gi : ci.1.1.1=(q1 hn k).1.1.1∧ci.1.2.1.1=(q1 hn k).1.2.1.1 ∧
   ci.1.2.2.1=(q1 hn k).1.2.2.1:=⟨rfl,rfl,rfl⟩
  dsimp only[qB,q3] at g2;dsimp only[qB,q1] at gi;dsimp only[su,sv]
  clear b1 b3 AY Db;clear_value s r c2 ci e1 c1 c3 e3;rcases Un with h|h|h|h <;>
   simp only[h,Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte,
    zero_mul,one_mul,zero_add,true_implies,false_implies,and_true,true_and] at AU ⊢
  · rw[dif_pos (by omega)] at g2 gi;dsimp only[val_zero,val_one,za] at g2 gi;omega
  · rw[dif_neg (by omega),dif_pos (by omega)] at g2 gi
    dsimp only[val_zero,val_two] at g2 gi;omega
  · rw[dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)] at g2 gi
    dsimp only[val_one,za] at g2 gi;omega
  · rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)] at g2 gi
    dsimp only[val_zero,val_two] at g2 gi;omega
 dsimp only[su,sv] at cc ⊢
 set p1:=xL hn k;set p3:=q4 hn k
 have e1d : e1=(q8 Yq p1).1:=rfl;have c1d : c1=(q8 Yq p1).2:=rfl
 have c3d : c3=(q8 Yq p3).1:=rfl;have e3d : e3=(q8 Yq p3).2:=rfl
 rw[← e1d,← c1d] at b1;rw[← c3d,← e3d] at b3;clear e1d c1d c3d e3d
 clear_value s r e1 c1 c2 c3 e3 ci p1 p3
 have u1 : p1.1=s*n+r:=AY;have u3 : p3.1=s*n+r+1:=Db
 have : r+1 < n:=v_ (Nat.add_lt_add_right Az 1)
  (Nat.sub_add_cancel Yq).le;clear AY Db
 rcases Un with hs|hs|hs|hs <;>
  simp only[hs,Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte,zero_mul,one_mul,
   zero_add,true_implies,false_implies,and_true,true_and] at cc AU u1 u3 ⊢
 · obtain ⟨a1,a2,a3,x,y,z⟩:=b1.1 (by linarith)
   obtain ⟨u,v,w,d1,d2,d3⟩:=b3.1 (by linarith);clear b1 b3
   exact ⟨⟨u1▸x,y,z⟩,cc.1,⟨u3▸u,v,w⟩,u1▸a1,a2,a3,
     by rw[d1,u3],d2,d3,cc.2⟩
 · obtain ⟨a1,a2,a3,x,y,z⟩:=b1.2.1 (by linarith) (by linarith)
   obtain ⟨u,v,w,d1,d2,d3⟩:=b3.2.1 (by linarith) (by linarith);clear b1 b3
   exact ⟨⟨x,by rw[y,u1];omega,z⟩,cc.1,⟨u,by rw[v,u3];omega,w⟩,
     a1,by rw[a2,u1];omega,a3,d1,by rw[d2,u3];omega,d3,cc.2⟩
 · obtain ⟨a1,a2,a3,x,y,z⟩:=b1.2.2.1 (by linarith) (by linarith)
   obtain ⟨u,v,w,d1,d2,d3⟩:=b3.2.2.1 (by linarith) (by linarith);clear b1 b3
   exact ⟨⟨by rw[x,u1];omega,y,z⟩,cc.1,⟨by rw[u,u3];omega,v,w⟩,
     by rw[a1,u1];omega,a2,a3,by rw[d1,u3];omega,d2,d3,cc.2⟩
 · obtain ⟨a1,a2,a3,x,y,z⟩:=b1.2.2.2 (by linarith)
   obtain ⟨u,v,w,d1,d2,d3⟩:=b3.2.2.2 (by linarith);clear b1 b3
   exact ⟨⟨x,by rw[y,u1];omega,z⟩,cc.1,⟨u,by rw[v,u3];omega,w⟩,
     a1,by rw[a2,u1];omega,a3,d1,by rw[d2,u3];omega,d3,cc.2⟩
private lemma kv {n : ℕ} : ∀ (M : D_ n) (c x y : qB n), x ≠ y → qI c x → qI c y →
 (∀ z : qB n, qI c z → z = x ∨ z = y) → (s(qA c, qA x) ∈ M.1 ↔ s(qA c, qA y) ∉ M.1) := by
 intro M c x y UX Fj HF Yw;obtain ⟨z,⟨Dq,BM⟩,yL⟩:=x5 M c;rcases Yw z Dq with rfl|rfl
 · refine ⟨fun _ hy=>UX (yL y ⟨HF,hy⟩).symm,fun _=>BM⟩
 · refine ⟨fun hx=>absurd (yL x ⟨Fj,hx⟩) UX,fun hy=>absurd BM hy⟩
private lemma kw {n : ℕ} : ∀ (M : D_ n) (Vn Vo c₃ Vs e₃ cᵢₙ : qB n),
 Vs ≠ Vo → Vn ≠ c₃ → Vn ≠ cᵢₙ → c₃ ≠ cᵢₙ → Vo ≠ e₃ → qI Vn Vs → qI Vn Vo →
 qI Vo c₃ → qI Vo cᵢₙ → qI c₃ e₃ → (∀ z, qI Vn z → z = Vs ∨ z = Vo) →
 (∀ z, qI Vo z → z = Vn ∨ z = c₃ ∨ z = cᵢₙ) → (∀ z, qI c₃ z → z = Vo ∨ z = e₃) →
 let WG := s(qA Vn, qA Vs) ∈ M.1;let m₃ := s(qA c₃, qA e₃) ∈ M.1;let mᵢ := s(qA Vo, qA cᵢₙ) ∈ M.1
 (mᵢ → WG ∧ m₃) ∧ (¬mᵢ → (WG ↔ ¬m₃)) ∧ (s(qA Vn, qA Vo) ∈ M.1 ↔ ¬WG) ∧
 (s(qA Vo, qA c₃) ∈ M.1 ↔ ¬m₃) := by
 intro M Vn Vo c₃ Vs e₃ cᵢₙ Z3 BL CY CW CP
  ha1e Cy Cz EK ha3e hall1 hall2 hall3
 have d1 : s(qA Vn,qA Vo) ∈ M.1 ↔ s(qA Vn,qA Vs) ∉ M.1 :=
  kv M Vn Vo Vs Z3.symm Cy ha1e fun z hz=>(hall1 z hz).symm
 have d3 : s(qA Vo,qA c₃) ∈ M.1 ↔ s(qA c₃,qA e₃) ∉ M.1:=by
  rw[xg (a:=qA Vo)];exact kv M c₃ Vo e₃ CP (zM Cz) ha3e hall3
 obtain ⟨z,⟨Dq,BM⟩,yL⟩:=x5 M Vo;have EQ : s(qA Vn,qA Vo) ∈ M.1 ↔ z=Vn:=by
  rw[xg];exact ⟨fun h=>(yL Vn ⟨zM Cy,h⟩).symm,fun h=>h▸BM⟩
 have D0 : s(qA Vo,qA c₃) ∈ M.1 ↔ z=c₃:=⟨fun h=>(yL c₃ ⟨Cz,h⟩).symm,fun h=>h▸BM⟩
 have Cv : s(qA Vo,qA cᵢₙ) ∈ M.1 ↔ z=cᵢₙ:=⟨fun h=>(yL cᵢₙ ⟨EK,h⟩).symm,fun h=>h▸BM⟩
 refine ⟨fun hi=>?_,fun At=>?_,d1,d3⟩
 · have hz : z=cᵢₙ:=Cv.mp hi
   have Jk : s(qA Vn,qA Vo) ∉ M.1 :=
     fun h=>CY ((EQ.mp h).symm.trans hz)
   have Ji : s(qA Vo,qA c₃) ∉ M.1 :=
     fun h=>CW ((D0.mp h).symm.trans hz)
   exact ⟨O_.mp (mt d1.mpr Jk),O_.mp (mt d3.mpr Ji)⟩
 · have hzni : z≠cᵢₙ:=mt Cv.mpr At
   rcases hall2 z Dq with rfl|rfl|Fb
   · have Y5 : s(qA z,qA Vo) ∈ M.1:=EQ.mpr rfl
     have Ji : s(qA Vo,qA c₃) ∉ M.1 :=
       fun h=>BL (D0.mp h)
     exact ⟨fun h=>absurd h (d1.mp Y5), fun h=>absurd (d3.mpr h) Ji⟩
   · have hc23 : s(qA Vo,qA z) ∈ M.1:=D0.mpr rfl
     have Jk : s(qA Vn,qA Vo) ∉ M.1 :=
       fun h=>BL.symm (EQ.mp h)
     exact ⟨fun _=>d3.mp hc23, fun _=>O_.mp (mt d1.mpr Jk)⟩
   · exact absurd Fb hzni
private lemma kz {n : ℕ} (c z : qB n) (h : qI c z) : (z.1.1.1 = c.1.1.1 ∧ z.1.2.1.1 = c.1.2.1.1 ∧
 (z.1.2.2.1 = (c.1.2.2.1 + 1) % 4 ∨ z.1.2.2.1 = (c.1.2.2.1 + 3) % 4)) ∨
 (c.1.2.2.1 = 0 ∧ z.1.1.1 = c.1.1.1 + 1 ∧ z.1.2.1.1 = c.1.2.1.1 ∧ z.1.2.2.1 = 2) ∨
 (c.1.2.2.1 = 2 ∧ c.1.1.1 = z.1.1.1 + 1 ∧ z.1.2.1.1 = c.1.2.1.1 ∧ z.1.2.2.1 = 0) ∨
 (c.1.2.2.1 = 1 ∧ z.1.1.1 = c.1.1.1 ∧ z.1.2.1.1 = c.1.2.1.1 + 1 ∧ z.1.2.2.1 = 3) ∨
 (c.1.2.2.1 = 3 ∧ z.1.1.1 = c.1.1.1 ∧ c.1.2.1.1 = z.1.2.1.1 + 1 ∧ z.1.2.2.1 = 1) := by
 have:=c.1.2.2.2;have:=z.1.2.2.2
 rcases h with ⟨hu,hv,hd|hd⟩|⟨hv,⟨h1,h2,hu⟩|⟨h1,h2,hu⟩⟩ |
  ⟨hu,⟨h1,h2,hv⟩ | ⟨h1,h2,hv⟩⟩
 · exact A_ ⟨(xw hu).symm,(xw hv).symm,by omega⟩
 · exact A_ ⟨(xw hu).symm,(xw hv).symm,by omega⟩
 · exact B_ (A_ ⟨h1,hu,(xw hv).symm,h2⟩)
 · exact B_ (B_ (A_ ⟨h2,hu,(xw hv).symm,h1⟩))
 · exact B_ (B_ (B_ (A_ ⟨h1,(xw hu).symm,hv,h2⟩)))
 · exact B_ (B_ (B_ (B_ ⟨h2,(xw hu).symm,hv,h1⟩)))
private lemma vJ {n : ℕ} {c a b z : qB n} {u v d : ℕ} (b0 : Bool)
 (hc : c.1.1.1 = u ∧ c.1.2.1.1 = v ∧ c.1.2.2.1 = d)
 (ha : a.1.1.1 = u ∧ a.1.2.1.1 = v ∧ a.1.2.2.1 = (if b0 then (d + 3) % 4 else (d + 1) % 4))
 (hb : (d = 0 ∧ b.1.1.1 = u + 1 ∧ b.1.2.1.1 = v ∧ b.1.2.2.1 = 2) ∨
  (d = 2 ∧ u = b.1.1.1 + 1 ∧ b.1.2.1.1 = v ∧ b.1.2.2.1 = 0) ∨
  (d = 1 ∧ b.1.1.1 = u ∧ b.1.2.1.1 = v + 1 ∧ b.1.2.2.1 = 3) ∨
  (d = 3 ∧ b.1.1.1 = u ∧ v = b.1.2.1.1 + 1 ∧ b.1.2.2.1 = 1))
 (UT : let w := if b0 then (d + 1) % 4 else (d + 3) % 4
  (u = n ∧ w = 0) ∨ (v = n ∧ w = 1) ∨ (u = 0 ∧ w = 2) ∨ (v = 0 ∧ w = 3))
 (hz : qI c z) : z = a ∨ z = b := by
 have Yr : ∀ {x y : qB n},
  x.1.1.1=y.1.1.1∧x.1.2.1.1=y.1.2.1.1∧x.1.2.2.1=y.1.2.2.1 → x=y :=
  fun g=>s_ (p_ (f_ g.1) (p_ (f_ g.2.1) (f_ g.2.2)))
 have h0:=kz c z hz;rw[hc.1,hc.2.1,hc.2.2] at h0;rcases h0 with ⟨zu,zv,zd⟩|g|g|g|g
 · refine A_ (Yr ⟨zu.trans ha.1.symm,zv.trans ha.2.1.symm,?_⟩)
   have VW : z.1.2.2.1≠(if b0 then (d+1) % 4 else (d+3) % 4):=fun e=>by
     rcases UT with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
     exacts [z.2.1 ⟨zu.trans p,e.trans q⟩,z.2.2.1 ⟨zv.trans p,e.trans q⟩,
       z.2.2.2.1 ⟨zu.trans p,e.trans q⟩,z.2.2.2.2 ⟨zv.trans p,e.trans q⟩]
   cases b0<;>simp only[↓reduceIte,qa] at ha VW<;>omega
 all_goals exact B_ (Yr (by rcases hb with k|k|k|k<;>omega))
private lemma vK {n : ℕ} {c a b i z : qB n} {u v d : ℕ}
 (hc : c.1.1.1 = u ∧ c.1.2.1.1 = v ∧ c.1.2.2.1 = d)
 (ha : a.1.1.1 = u ∧ a.1.2.1.1 = v ∧ a.1.2.2.1 = (d + 1) % 4)
 (hb : b.1.1.1 = u ∧ b.1.2.1.1 = v ∧ b.1.2.2.1 = (d + 3) % 4)
 (hi : (d = 0 ∧ i.1.1.1 = u + 1 ∧ i.1.2.1.1 = v ∧ i.1.2.2.1 = 2) ∨
  (d = 2 ∧ u = i.1.1.1 + 1 ∧ i.1.2.1.1 = v ∧ i.1.2.2.1 = 0) ∨
  (d = 1 ∧ i.1.1.1 = u ∧ i.1.2.1.1 = v + 1 ∧ i.1.2.2.1 = 3) ∨
  (d = 3 ∧ i.1.1.1 = u ∧ v = i.1.2.1.1 + 1 ∧ i.1.2.2.1 = 1))
 (hz : qI c z) : z = a ∨ z = b ∨ z = i := by
 have Yr : ∀ {x y : qB n},
  x.1.1.1=y.1.1.1∧x.1.2.1.1=y.1.2.1.1∧x.1.2.2.1=y.1.2.2.1 → x=y :=
  fun g=>s_ (p_ (f_ g.1) (p_ (f_ g.2.1) (f_ g.2.2)))
 have h0:=kz c z hz;rw[hc.1,hc.2.1,hc.2.2] at h0;rcases h0 with ⟨zu,zv,zd|zd⟩|g|g|g|g
 · exact A_ (Yr ⟨zu.trans ha.1.symm,zv.trans ha.2.1.symm,zd.trans ha.2.2.symm⟩)
 · exact B_ (A_ (Yr ⟨zu.trans hb.1.symm,zv.trans hb.2.1.symm,zd.trans hb.2.2.symm⟩))
 all_goals exact B_ (B_ (Yr (by rcases hi with k|k|k|k<;>omega)))
private lemma vM {n : ℕ} (hn : 3 ≤ n) (Yq : 1 ≤ n) (k : xn n) :
 let e1 := (q8 Yq (xL hn k)).1; let c1 := (q8 Yq (xL hn k)).2
 let c2 := q3 hn k; let c3 := (q8 Yq (q4 hn k)).1
 let e3 := (q8 Yq (q4 hn k)).2; let ci := q1 hn k
 (∀ z, qI c1 z → z = e1 ∨ z = c2) ∧ (∀ z, qI c2 z → z = c1 ∨ z = c3 ∨ z = ci) ∧
 (∀ z, qI c3 z → z = c2 ∨ z = e3) := by
 dsimp only;obtain ⟨p1,p2,p3,YO,YQ,YN,YR⟩:=ku hn Yq k;set s:=k.1/(n-1);set r:=k.1 % (n-1)
 set e1:=(q8 Yq (xL hn k)).1;set c1:=(q8 Yq (xL hn k)).2
 set c2:=q3 hn k;set c3:=(q8 Yq (q4 hn k)).1;set e3:=(q8 Yq (q4 hn k)).2;set ci:=q1 hn k
 have Az : r < n - 1:=k_ k.1 (by omega)
 have Un : s=0∨s=1∨s=2∨s=3:=by
  have : s<4:=q_ (by have:=k.2;linarith);clear_value s;omega
 clear_value s r e1 c1 c2 c3 e3 ci;have e0' : n=n - 1+1:=by omega
 have e1' : n - r=n-1 - r+1:=by omega
 have e2' : n-1 - r=n-2 - r+1:=by omega
 have e3' : ∀ x:ℕ,x=r → r+1=x+1:=fun _ h=>c_ (· + 1) h.symm
 have e5' : ∀ x:ℕ,x=n-r → x=n-1 - r+1:=fun _ h=>h.trans e1'
 rcases Un with h|h|h|h<;>[have ps:=YO h;have ps:=YQ h;have ps:=YN h;have ps:=YR h] <;>
  clear YO YQ YN YR<;>rw[h] at p1 p2 p3 <;>
  [simp only[zero_add,Nat.reduceMod,↓reduceIte] at p1 p2 p3;
   simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at p1 p2 p3;
   simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at p1 p2 p3;
   simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at p1 p2 p3] <;>
  rcases ps with ⟨x1,y1,f1,x3,y3,f3,xi,yi,fi⟩
 · exact ⟨fun z hz=>(vJ true p1 p2 (B_ (A_ ⟨rfl,e3' _ x1,y1,f1⟩))
       (B_ (B_ (B_ ⟨rfl,rfl⟩))) hz).symm,
     fun z hz=>vK p2 p1 p3 (B_ (B_ (A_ ⟨rfl,xi,yi,fi⟩))) hz,
     fun z hz=>vJ false p3 p2 (A_ ⟨rfl,x3,y3,f3⟩)
       (B_ (B_ (B_ ⟨rfl,rfl⟩))) hz⟩
 · exact ⟨fun z hz=>(vJ true p1 p2 (B_ (B_ (B_ ⟨rfl,x1,e3' _ y1,f1⟩)))
       (A_ ⟨rfl,rfl⟩) hz).symm,
     fun z hz=>vK p2 p1 p3 (B_ (A_ ⟨rfl,e0'.trans (c_ (· + 1) xi.symm),yi,fi⟩)) hz,
     fun z hz=>vJ false p3 p2 (B_ (B_ (A_ ⟨rfl,x3,y3,f3⟩)))
       (A_ ⟨rfl,rfl⟩) hz⟩
 · exact ⟨fun z hz=>(vJ true p1 p2 (A_ ⟨rfl,e5' _ x1,y1,f1⟩)
       (B_ (A_ ⟨rfl,rfl⟩)) hz).symm,
     fun z hz=>vK p2 p1 p3 (B_ (B_ (B_ ⟨rfl,xi,e0'.trans (c_ (· + 1) yi.symm),fi⟩))) hz,
     fun z hz=>vJ false p3 p2 (B_ (A_ ⟨rfl,e2'.trans (c_ (· + 1) x3.symm),y3,f3⟩))
       (B_ (A_ ⟨rfl,rfl⟩)) hz⟩
 · exact ⟨fun z hz=>(vJ true p1 p2 (B_ (B_ (A_ ⟨rfl,x1,e5' _ y1,f1⟩)))
       (B_ (B_ (A_ ⟨rfl,rfl⟩))) hz).symm,
     fun z hz=>vK p2 p1 p3 (A_ ⟨rfl,xi,yi,fi⟩) hz, fun z hz=>vJ false p3 p2
       (B_ (B_ (B_ ⟨rfl,x3,e2'.trans (c_ (· + 1) y3.symm),f3⟩)))
       (B_ (B_ (A_ ⟨rfl,rfl⟩))) hz⟩
private lemma vN {n : ℕ} (hn : 3 ≤ n) (Yq : 1 ≤ n) : ∀ (M : D_ n) (k : xn n),
 let Vn := (q8 Yq (xL hn k)).2;let Vo := q3 hn k;let c₃ := (q8 Yq (q4 hn k)).1
 (xI hn k ∈ M.1 → xF Yq (xL hn k) ∈ M.1 ∧ xF Yq (q4 hn k) ∈ M.1) ∧ (xI hn k ∉ M.1 →
  (xF Yq (xL hn k) ∈ M.1 ↔ xF Yq (q4 hn k) ∉ M.1)) ∧
 (s(qA Vn, qA Vo) ∈ M.1 ↔ xF Yq (xL hn k) ∉ M.1) ∧
 (s(qA Vo, qA c₃) ∈ M.1 ↔ xF Yq (q4 hn k) ∉ M.1) := by
 intro M k;dsimp only;obtain ⟨w1,w2,w3⟩:=vM hn Yq k;obtain ⟨p1,p2,p3,YO,YQ,YN,YR⟩:=ku hn Yq k
 dsimp only[xF,xI] at p1 p2 p3 YO YQ YN YR w1 w2 w3 ⊢
 have Cv : qI (q3 hn k) (q1 hn k):=(xK hn k).2.2.2.1
 set s:=k.1/(n-1);set r:=k.1 % (n-1);set e1:=(q8 Yq (xL hn k)).1;set c1:=(q8 Yq (xL hn k)).2
 set c2:=q3 hn k;set c3:=(q8 Yq (q4 hn k)).1;set e3:=(q8 Yq (q4 hn k)).2;set ci:=q1 hn k
 have Az : r < n - 1:=k_ k.1 (by omega)
 have Un : s=0∨s=1∨s=2∨s=3:=by
  have : s<4:=q_ (by have:=k.2;linarith);clear_value s;omega
 simp only[xg (a:=qA e1)];clear_value s r e1 c1 c2 c3 e3 ci;have QP : ∀ {x y : qB n},
  (x.1.1.1=y.1.1.1∧x.1.2.1.1=y.1.2.1.1 ∧
   ((x.1.2.2.1+1) % 4=y.1.2.2.1∨(y.1.2.2.1+1) % 4=x.1.2.2.1)) ∨
  (x.1.2.1.1=y.1.2.1.1∧((x.1.2.2.1=0∧y.1.2.2.1=2∧y.1.1.1=x.1.1.1+1) ∨
   (y.1.2.2.1=0∧x.1.2.2.1=2∧x.1.1.1=y.1.1.1+1))) ∨
  (x.1.1.1=y.1.1.1∧((x.1.2.2.1=1∧y.1.2.2.1=3∧y.1.2.1.1=x.1.2.1.1+1) ∨
   (y.1.2.2.1=1∧x.1.2.2.1=3∧x.1.2.1.1=y.1.2.1.1+1))) →
  qI x y:=by dsimp only[qI];simp only[ext_iff];exact id
 have nd : ∀ {x y : qB n},x.1.2.2.1≠y.1.2.2.1 → x≠y :=
  fun h e=>h (c_ (fun z : qB n=>z.1.2.2.1) e)
 have ca2 : ∀ {x y : qB n},x.1.2.1.1=y.1.2.1.1 →
  ((x.1.2.2.1=0∧y.1.2.2.1=2∧y.1.1.1=x.1.1.1+1) ∨
   (y.1.2.2.1=0∧x.1.2.2.1=2∧x.1.1.1=y.1.1.1+1)) → qI x y :=
  fun a b=>QP (B_ (A_ ⟨a,b⟩))
 have ca3 : ∀ {x y : qB n},x.1.1.1=y.1.1.1 →
  ((x.1.2.2.1=1∧y.1.2.2.1=3∧y.1.2.1.1=x.1.2.1.1+1) ∨
   (y.1.2.2.1=1∧x.1.2.2.1=3∧x.1.2.1.1=y.1.2.1.1+1)) → qI x y :=
  fun a b=>QP (B_ (B_ ⟨a,b⟩))
 obtain ⟨a1,a3,n1,n2,n3,n4,n5,a12,a23⟩ :
  qI c1 e1∧qI c3 e3∧e1≠c2∧c1≠c3∧c1≠ci ∧
  c3≠ci∧c2≠e3∧qI c1 c2∧qI c2 c3:=by
  clear w1 w2 w3 Cv M;have e1' : n - r=n-1 - r+1:=by omega
  have e2' : n-1 - r=n-2 - r+1:=by omega
  rcases Un with h|h|h|h<;>[have ps:=YO h;have ps:=YQ h;have ps:=YN h;have ps:=YR h] <;>
   clear YO YQ YN YR<;>rw[h] at p1 p2 p3 <;>
   [simp only[zero_add,Nat.reduceMod,↓reduceIte] at p1 p2 p3;
    simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at p1 p2 p3;
    simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at p1 p2 p3;
    simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at p1 p2 p3]<;>(
   rcases p1 with ⟨u1,v1,d1⟩;rcases p2 with ⟨u2,v2,d2⟩;rcases p3 with ⟨u3,v3,d3⟩
   rcases ps with ⟨x1,y1,f1,x3,y3,f3,_,_,fi⟩
   exact ⟨by first | exact ca2 (v1.trans y1.symm) (A_ ⟨d1,f1,x1.trans (u1▸e1')⟩) |
               exact ca2 (v1.trans y1.symm) (B_ ⟨f1,d1,u1.trans (c_ (· + 1) x1.symm)⟩) |
               exact ca3 (u1.trans x1.symm) (A_ ⟨d1,f1,y1.trans (v1▸e1')⟩) |
               exact ca3 (u1.trans x1.symm) (B_ ⟨f1,d1,v1.trans (c_ (· + 1) y1.symm)⟩),
     by first | exact ca2 (v3.trans y3.symm) (A_ ⟨d3,f3,x3.trans (c_ (· + 1) u3.symm)⟩) |
          exact ca2 (v3.trans y3.symm) (B_ ⟨f3,d3,u3.trans (x3▸e2')⟩) |
          exact ca3 (u3.trans x3.symm) (A_ ⟨d3,f3,y3.trans (c_ (· + 1) v3.symm)⟩) |
          exact ca3 (u3.trans x3.symm) (B_ ⟨f3,d3,v3.trans (y3▸e2')⟩),
     nd (by rw[f1,d2];nofun),nd (by rw[d1,d3];nofun),
     nd (by rw[d1,fi];nofun),nd (by rw[d3,fi];nofun),nd (by rw[d2,f3];nofun),
     QP (A_ ⟨u1.trans u2.symm,v1.trans v2.symm,B_ (by rw[d1,d2])⟩),
     QP (A_ ⟨u2.trans u3.symm,v2.trans v3.symm,B_ (by rw[d2,d3])⟩)⟩)
 exact kw M c1 c2 c3 e1 e3 ci n1 n2 n3 n4 n5 a1 a12 a23 Cv a3 w1 w2 w3
private lemma vO {n : ℕ} (hn : 3 ≤ n) (Yq : 1 ≤ n) (M : D_ n) (s : Fin 4) :
 let yC : xp n := ⟨s.1 * n + (n - 1),by have:=M_ n (show s.1 ≤ 3 by omega);omega⟩
 let yJ : xp n := ⟨((s.1 + 1) % 4) * n,by
  have:=M_ n (show (s.1 + 1) % 4 ≤ 3 by omega);omega⟩
 (s(qA (q8 Yq yC).2, qA (q8 Yq yJ).1) ∈ M.1 ↔ xF Yq yC ∉ M.1) ∧
 (xF Yq yC ∈ M.1 ↔ xF Yq yJ ∈ M.1):=by
 intro yC yJ;have hp : ∀ (x a b : qB n),
  (x.1.1.1=a.1.1.1∧x.1.2.1.1=a.1.2.1.1∧x.1.2.2.1=a.1.2.2.1) ∨
  (x.1.1.1=b.1.1.1∧x.1.2.1.1=b.1.2.1.1∧x.1.2.2.1=b.1.2.2.1) → x=a∨x=b :=
  fun _ _ _ h=>h.imp (fun g=>s_ (p_ (f_ g.1) (p_ (f_ g.2.1) (f_ g.2.2))))
   (fun g=>s_ (p_ (f_ g.1) (p_ (f_ g.2.1) (f_ g.2.2))))
 have nd : ∀ {x y : qB n},x.1.2.2.1≠y.1.2.2.1 → x≠y :=
  fun h e=>h (c_ (fun c : qB n=>c.1.2.2.1) e)
 have ca : ∀ {x y : qB n}, x.1.1.1=y.1.1.1∧x.1.2.1.1=y.1.2.1.1 ∧
  ((x.1.2.2.1+1) % 4=y.1.2.2.1∨(y.1.2.2.1+1) % 4=x.1.2.2.1) ∨
  x.1.2.1.1=y.1.2.1.1∧(x.1.2.2.1=0∧y.1.2.2.1=2∧y.1.1.1=x.1.1.1+1 ∨
   y.1.2.2.1=0∧x.1.2.2.1=2∧x.1.1.1=y.1.1.1+1) ∨
  x.1.1.1=y.1.1.1∧(x.1.2.2.1=1∧y.1.2.2.1=3∧y.1.2.1.1=x.1.2.1.1+1 ∨
   y.1.2.2.1=1∧x.1.2.2.1=3∧x.1.2.1.1=y.1.2.1.1+1) → qI x y:=by
  dsimp only[qI];simp only[ext_iff];exact id
 have JE : ∀ {c a b : qB n}, (∀ z : qB n,qI c z →
  (z.1.1.1=a.1.1.1∧z.1.2.1.1=a.1.2.1.1∧z.1.2.2.1=a.1.2.2.1) ∨
  (z.1.1.1=b.1.1.1∧z.1.2.1.1=b.1.2.1.1∧z.1.2.2.1=b.1.2.2.1)) →
  ∀ z,qI c z → z=a∨z=b:=fun h z hz=>hp z _ _ (h z hz)
 have go : ∀ (e1 c1 c2 e2 : qB n), (e1.1.1.1=n - 1∧e1.1.2.1.1=0∧e1.1.2.2.1=0 ∧
  c1.1.1.1=n∧c1.1.2.1.1=0∧c1.1.2.2.1=2 ∧
  c2.1.1.1=n∧c2.1.2.1.1=0∧c2.1.2.2.1=1 ∧
  e2.1.1.1=n∧e2.1.2.1.1=1∧e2.1.2.2.1=3) ∨
  (e1.1.1.1=n∧e1.1.2.1.1=n - 1∧e1.1.2.2.1=1 ∧
   c1.1.1.1=n∧c1.1.2.1.1=n∧c1.1.2.2.1=3 ∧
   c2.1.1.1=n∧c2.1.2.1.1=n∧c2.1.2.2.1=2 ∧
   e2.1.1.1=n - 1∧e2.1.2.1.1=n∧e2.1.2.2.1=0) ∨
  (e1.1.1.1=1∧e1.1.2.1.1=n∧e1.1.2.2.1=2 ∧
   c1.1.1.1=0∧c1.1.2.1.1=n∧c1.1.2.2.1=0 ∧
   c2.1.1.1=0∧c2.1.2.1.1=n∧c2.1.2.2.1=3 ∧
   e2.1.1.1=0∧e2.1.2.1.1=n - 1∧e2.1.2.2.1=1) ∨
  (e1.1.1.1=0∧e1.1.2.1.1=1∧e1.1.2.2.1=3 ∧
   c1.1.1.1=0∧c1.1.2.1.1=0∧c1.1.2.2.1=1 ∧
   c2.1.1.1=0∧c2.1.2.1.1=0∧c2.1.2.2.1=0 ∧
   e2.1.1.1=1∧e2.1.2.1.1=0∧e2.1.2.2.1=2) →
  qI c1 e1∧qI c2 e2∧qI c1 c2∧e1≠c2∧e2≠c1∧(∀ z,qI c1 z → z=e1∨z=c2) ∧
  (∀ z,qI c2 z → z=e2∨z=c1):=by
  clear yC yJ M;have cl : ∀ {c z : qB n} (a b d:ℕ),c.1.1.1=a → c.1.2.1.1=b → c.1.2.2.1=d →
   qI c z →
   (z.1.1.1=a∧z.1.2.1.1=b∧(z.1.2.2.1=(d+1) % 4∨z.1.2.2.1=(d+3) % 4)) ∨
   (d=0∧z.1.1.1=a+1∧z.1.2.1.1=b∧z.1.2.2.1=2) ∨
   (d=2∧a=z.1.1.1+1∧z.1.2.1.1=b∧z.1.2.2.1=0) ∨
   (d=1∧z.1.1.1=a∧z.1.2.1.1=b+1∧z.1.2.2.1=3) ∨
   (d=3∧z.1.1.1=a∧b=z.1.2.1.1+1∧z.1.2.2.1=1) :=
   fun _ _ _ e1 e2 e3 h=>by have:=kz _ _ h;rwa [e1,e2,e3] at this
  have nm : n=n - 1+1:=by omega
  rintro e1 c1 c2 e2 (g | g | g | g)<;>(
   rcases g with ⟨u1,v1,d1,u2,v2,d2,u3,v3,d3,u4,v4,d4⟩;have a1 : qI c1 e1:=ca (by
    rw[u2,v2,d2,u1,v1,d1];first | (norm_num;done) | (norm_num;exact nm))
   have a2 : qI c2 e2:=ca (by
    rw[u3,v3,d3,u4,v4,d4];first | (norm_num;done) | (norm_num;exact nm))
   have a3 : qI c1 c2:=ca (A_ ⟨u2.trans u3.symm,v2.trans v3.symm,
    by rw[d2,d3];norm_num⟩)
   have w1 : ∀ z,qI c1 z → z=e1∨z=c2:=JE fun z hz=>by
    have hc:=cl _ _ _ u2 v2 d2 hz;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,
     false_and,true_and,false_or,or_false] at hc
    rcases hc with ⟨zu,zv,e|e⟩|⟨h1,h2,h3⟩
    · first | exact (z.2.1 ⟨zu,e⟩).elim | exact (z.2.2.1 ⟨zv,e⟩).elim |
        exact (z.2.2.2.1 ⟨zu,e⟩).elim | exact (z.2.2.2.2 ⟨zv,e⟩).elim
    · exact B_ ⟨zu.trans u3.symm,zv.trans v3.symm,e.trans d3.symm⟩
    · rw[u1,v1,d1];exact A_ ⟨by omega,by omega,by omega⟩
   have w2 : ∀ z,qI c2 z → z=e2∨z=c1:=JE fun z hz=>by
    have hc:=cl _ _ _ u3 v3 d3 hz;simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,
     false_and,true_and,false_or,or_false] at hc
    rcases hc with ⟨zu,zv,e|e⟩|⟨h1,h2,h3⟩
    · exact B_ ⟨zu.trans u2.symm,zv.trans v2.symm,e.trans d2.symm⟩
    · first | exact (z.2.1 ⟨zu,e⟩).elim | exact (z.2.2.1 ⟨zv,e⟩).elim |
        exact (z.2.2.2.1 ⟨zu,e⟩).elim | exact (z.2.2.2.2 ⟨zv,e⟩).elim
    · rw[u4,v4,d4];exact A_ ⟨by omega,by omega,by omega⟩
   exact ⟨a1,a2,a3,nd (by rw[d1,d3];norm_num),nd (by rw[d4,d2];norm_num),w1,w2⟩)
 obtain ⟨a1,a2,a12,n1,n2,all1,all2⟩:=go (q8 Yq yC).1 (q8 Yq yC).2
  (q8 Yq yJ).1 (q8 Yq yJ).2 (by
   dsimp only[yC,yJ,q8];fin_cases s<;>dsimp only[val_zero,val_one,val_two,za]
   · rw[dif_pos (by omega),dif_neg (by omega),dif_pos (by omega)]
     exact A_ (by dsimp only[val_zero,val_one,val_two,za];omega)
   · rw[dif_neg (by omega),dif_pos (by omega),dif_neg (by omega),dif_neg (by omega),
         dif_pos (by omega)]
     exact B_ (A_ (by dsimp only[val_zero,val_one,val_two,za];omega))
   · rw[dif_neg (by omega),dif_neg (by omega),dif_pos (by omega),dif_neg (by omega),
         dif_neg (by omega),dif_neg (by omega)]
     exact B_ (B_ (A_
       (by dsimp only[val_zero,val_one,val_two,za];omega)))
   · rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
     exact B_ (B_ (B_
       (by dsimp only[val_zero,val_one,val_two,za];omega))))
 have d1:=kv M _ _ _ n1 a1 a12 all1;have d2:=kv M _ _ _ n2 a2 (zM a12) all2;dsimp only[xF]
 simp only[xg (a:=qA (q8 Yq yC).1), xg (a:=qA (q8 Yq yJ).1)
  (b:=qA (q8 Yq yC).2)] at d1 d2 ⊢
 exact ⟨⟨fun h e=>d1.mp e h,fun h=>O_.mp (mt d1.mpr h)⟩,d1.trans d2.symm⟩
private lemma vP {n : ℕ} (hn : 3 ≤ n) (Yq : 1 ≤ n) : (∀ (M : D_ n) (s : Fin 4),
 qN Yq M.1 ⟨s.1 * n + (n - 1), by
  have : s.1 * n ≤ 3 * n := M_ n (by omega); omega⟩ =
  qN Yq M.1 ⟨((s.1+1) % 4)*n,by
   have : ((s.1+1) % 4)*n≤3*n:=M_ n (by omega);omega⟩) ∧
 (∀ (M : D_ n) (k : xn n), if xI hn k ∈ M.1 then qN Yq M.1 (xL hn k)=k.1 % 2 ∧
  qN Yq M.1 (q4 hn k)=1 - k.1 % 2
  else qN Yq M.1 (q4 hn k)=qN Yq M.1 (xL hn k)):=by
 let yC : Fin 4 → xp n:=fun s =>
  ⟨s.1*n+(n-1),by have : s.1*n≤3*n:=M_ n (by omega);omega⟩
 let yJ : Fin 4 → xp n:=fun s=>⟨((s.1+1) % 4)*n,by
  have : ((s.1+1) % 4)*n≤3*n:=M_ n (by omega);omega⟩
 have kT:=fun (M : D_ n) (s : Fin 4)=>vO hn Yq M s;have ZK : ∀ (M : D_ n) (s : Fin 4),
  qN Yq M.1 (yC s)=qN Yq M.1 (yJ s):=fun M s=>by
  have DB : zO (yC s)=zO (yJ s):=by
   dsimp only[zO,yC,yJ];fin_cases s<;>dsimp only[val_zero,val_one,val_two,za] <;>
    split_ifs<;>first | omega | (simp only[beq_eq_beq];omega)
  dsimp only[qN];rw[DB];by_cases h : xF Yq (yC s) ∈ M.1
  · rw[if_pos h,if_pos ((kT M s).2.mp h)]
  · rw[if_neg h,if_neg (mt (kT M s).2.mpr h)]
 have yj:=vN hn Yq;have ZL : ∀ (M : D_ n) (k : xn n), if xI hn k ∈ M.1 then
  qN Yq M.1 (xL hn k)=k.1 % 2∧qN Yq M.1 (q4 hn k)=1 - k.1 % 2
  else qN Yq M.1 (q4 hn k)=qN Yq M.1 (xL hn k):=fun M k=>by
  have DB : zO (xL hn k)=(k.1 % 2 == 0)∧zO (q4 hn k)=(k.1 % 2 == 1):=by
   have h1 : ∀ (s r:ℕ) (ht : s*n+r<4*n),s<4 → r < n →
    zO ⟨s*n+r,ht⟩ = ((s*(n-1)+r) % 2 == 0):=fun s r _ hs hr=>by
    dsimp only[zO];rcases (zb s (by omega)) with rfl|rfl|rfl|rfl
    · rw[if_pos (by omega)];simp only[zero_mul,zero_add]
    · rw[if_neg (by omega),if_pos (by omega)];simp only[beq_eq_beq];omega
    · rw[if_neg (by omega),if_neg (by omega),if_pos (by omega)];simp only[beq_eq_beq];omega
    · rw[if_neg (by omega),if_neg (by omega),if_neg (by omega)];simp only[beq_eq_beq];omega
   have hs : k.1/(n-1)<4:=q_ (by have:=k.2;omega)
   have hr : k.1 % (n-1) < n - 1:=k_ k.1 (by omega)
   have AU : k.1/(n-1)*(n-1)+k.1 % (n-1)=k.1:=by
    rw[mul_comm];exact h_ k.1 (n-1)
   refine ⟨(h1 _ _ _ hs (by omega)).trans (by rw[AU]),
     (h1 _ (k.1 % (n-1)+1) _ hs (by omega)).trans ?_⟩
   rw[← add_assoc,AU];cases g1 : (k.1+1) % 2 == 0<;>cases g2 : k.1 % 2 == 1 <;>
    simp only[beq_iff_eq,beq_eq_false_iff_ne] at g1 g2<;>first | rfl | omega
  obtain ⟨Ep,C9,_,_⟩:=yj M k;have BX : k.1 % 2=0∨k.1 % 2=1:=by omega
  dsimp only[qN];rw[DB.1,DB.2];by_cases hc : xI hn k ∈ M.1<;>[rw[if_pos hc];rw[if_neg hc]]
  · rw[if_pos (Ep hc).1,if_pos (Ep hc).2];rcases BX with h|h<;>(rw[h];norm_num)
  · by_cases CF : xF Yq (q4 hn k) ∈ M.1
    · rw[if_pos CF,if_neg fun h=>(C9 hc).mp h CF];rcases BX with h|h<;>(rw[h];norm_num)
    · rw[if_neg CF,if_pos (O_.mp fun h=>CF (O_.mp (mt (C9 hc).mpr h)))]
      rcases BX with h|h<;>(rw[h];norm_num)
 exact ⟨ZK,ZL⟩
private lemma vQ {n : ℕ} (hn : 3 ≤ n) (Yq : 1 ≤ n) (cb cw : qB n)
 (UI : cb.1.1.1 = cw.1.1.1) (UF : cb.1.2.1.1 = cw.1.2.1.1)
 (hd : (cb.1.2.2.1 + 1) % 4 = cw.1.2.2.1 ∨ (cw.1.2.2.1 + 1) % 4 = cb.1.2.2.1)
 (UZ : (cb.1.1.1 = n ∧ cb.1.2.1.1 = 0) ∨ (cb.1.1.1 = n ∧ cb.1.2.1.1 = n) ∨
  (cb.1.1.1 = 0 ∧ cb.1.2.1.1 = n) ∨ (cb.1.1.1 = 0 ∧ cb.1.2.1.1 = 0)) :
 let yC : Fin 4 → xp n := fun s =>
  ⟨s.1 * n + (n - 1), by have : s.1 * n ≤ 3 * n := M_ n (by omega); omega⟩
 let yJ (s : Fin 4) : xp n:=⟨((s.1+1) % 4)*n,
  by have:=M_ n (show (s.1+1) % 4≤3 by omega);omega⟩
 ∃ s : Fin 4,s(qA cb,qA cw)=s(qA (q8 Yq (yC s)).2, qA (q8 Yq (yJ s)).1):=by
 intro yC yJ;set u:=cb.1.1.1;set v:=cb.1.2.1.1;have Yr : ∀ (x y : qB n),
  x.1.1.1=y.1.1.1 → x.1.2.1.1=y.1.2.1.1 → x.1.2.2.1=y.1.2.2.1 → x=y :=
  fun _ _ a c d=>s_ (p_ (f_ a) (p_ (f_ c) (f_ d)))
 have zS : ∀ {x y p q : qB n},
  ((x.1.1.1=p.1.1.1∧x.1.2.1.1=p.1.2.1.1∧x.1.2.2.1=p.1.2.2.1 ∧
   y.1.1.1=q.1.1.1∧y.1.2.1.1=q.1.2.1.1∧y.1.2.2.1=q.1.2.2.1) ∨
   (x.1.1.1=q.1.1.1∧x.1.2.1.1=q.1.2.1.1∧x.1.2.2.1=q.1.2.2.1 ∧
    y.1.1.1=p.1.1.1∧y.1.2.1.1=p.1.2.1.1∧y.1.2.2.1=p.1.2.2.1)) →
  s(qA x,qA y)=s(qA p,qA q):=by
  rintro x y p q (⟨a1,a2,a3,b1,b2,b3⟩ | ⟨a1,a2,a3,b1,b2,b3⟩)
  · rw[Yr x p a1 a2 a3,Yr y q b1 b2 b3]
  · rw[Yr x q a1 a2 a3,Yr y p b1 b2 b3,xg]
 have Zl : ∀ (s : Fin 4) (ea eb:ℕ),(yC s).1=ea → (yJ s).1=eb →
  ((ea=n - 1∧eb=n∧u=n∧v=0)∨(ea=2*n - 1∧eb=2*n∧u=n∧v=n) ∨
   (ea=3*n - 1∧eb=3*n∧u=0∧v=n)∨(ea=4*n - 1∧eb=0∧u=0∧v=0)) →
  s(qA cb,qA cw) =
  s(qA (q8 Yq (yC s)).2, qA (q8 Yq (yJ s)).1):=by
  intro s ea eb Aa BO BZ;clear UZ;set te:=yC s;set tb:=yJ s;have pe:=kt Yq te;have pb:=kt Yq tb
  set c1:=(q8 Yq te).2;set c2:=(q8 Yq tb).1;clear_value te tb c1 c2;have dc : ∀ (p q:ℕ),
   ((u=n∧v=0∧p=2∧q=1)∨(u=n∧v=n∧p=3∧q=2) ∨
    (u=0∧v=n∧p=0∧q=3)∨(u=0∧v=0∧p=1∧q=0)) →
   c1.1.1.1=u → c1.1.2.1.1=v → c1.1.2.2.1=p →
   c2.1.1.1=u → c2.1.2.1.1=v → c2.1.2.2.1=q → s(qA cb,qA cw) =
   s(qA c1,qA c2):=fun p q Bb x1 x2 x3 y1 y2 y3=>by
   have d2 : ∀ z : qB n,z.1.1.1=u → z.1.2.1.1=v →
    z.1.2.2.1=p∨z.1.2.2.1=q:=fun z zu zv=>by
    have:=z.1.2.2.2;have ⟨n0,n1,n2,n3⟩:=z.2;rcases Bb with ⟨a,c,rfl,rfl⟩|⟨a,c,rfl,rfl⟩ |
     ⟨a,c,rfl,rfl⟩ | ⟨a,c,rfl,rfl⟩
    · have p1 : z.1.2.2.1≠0:=fun e=>n0 ⟨zu.trans a,e⟩
      have p2 : z.1.2.2.1≠3:=fun e=>n3 ⟨zv.trans c,e⟩;omega
    · have p1 : z.1.2.2.1≠0:=fun e=>n0 ⟨zu.trans a,e⟩
      have p2 : z.1.2.2.1≠1:=fun e=>n1 ⟨zv.trans c,e⟩;omega
    · have p1 : z.1.2.2.1≠1:=fun e=>n1 ⟨zv.trans c,e⟩
      have p2 : z.1.2.2.1≠2:=fun e=>n2 ⟨zu.trans a,e⟩;omega
    · have p1 : z.1.2.2.1≠2:=fun e=>n2 ⟨zu.trans a,e⟩
      have p2 : z.1.2.2.1≠3:=fun e=>n3 ⟨zv.trans c,e⟩;omega
   have Gn:=d2 cb rfl rfl;have Cm:=d2 cw UI.symm UF.symm
   exact zS ((show (cb.1.2.2.1=p∧cw.1.2.2.1=q)∨(cb.1.2.2.1=q∧cw.1.2.2.1=p) by
    have : p<4∧q<4:=by rcases Bb with g|g|g|g<;>omega
    rcases Gn with e|e<;>rcases Cm with f|f
    · exfalso;rw[e,f] at hd;omega
    · exact A_ ⟨e,f⟩
    · exact B_ ⟨e,f⟩
    · exfalso;rw[e,f] at hd;omega).imp
    (fun k=>⟨x1.symm,x2.symm,k.1.trans x3.symm,
     UI.symm.trans y1.symm,UF.symm.trans y2.symm,k.2.trans y3.symm⟩)
    (fun k=>⟨y1.symm,y2.symm,k.1.trans y3.symm,
     UI.symm.trans x1.symm,UF.symm.trans x2.symm,k.2.trans x3.symm⟩))
  rcases BZ with ⟨e1,e2,a,c⟩|⟨e1,e2,a,c⟩|⟨e1,e2,a,c⟩|⟨e1,e2,a,c⟩ <;>
   rw[e1] at Aa<;>rw[e2] at BO
  · obtain ⟨_,_,_,a1,a2,a3⟩:=pe.1 (Aa▸Nat.sub_lt (by omega) Nat.one_pos)
    obtain ⟨b1,b2,b3,_,_,_⟩:=pb.2.1 (BO.symm.le) (by omega);clear pe pb
    exact dc 2 1 (A_ ⟨a,c,rfl,rfl⟩)
      (by rw[a1,Aa,Nat.sub_add_cancel Yq,a]) (a2.trans c.symm) a3
      (b1.trans a.symm) (by rw[b2,BO,Nat.sub_self,c]) b3
  · obtain ⟨_,_,_,a1,a2,a3⟩:=pe.2.1 (by omega) (by omega)
    obtain ⟨b1,b2,b3,_,_,_⟩:=pb.2.2.1 (BO.symm.le) (by omega);clear pe pb
    exact dc 3 2 (B_ (A_ ⟨a,c,rfl,rfl⟩)) (a1.trans a.symm)
      (by rw[a2,Aa,c];omega) a3 (by rw[b1,BO,a];omega)
      (b2.trans c.symm) b3
  · obtain ⟨_,_,_,a1,a2,a3⟩:=pe.2.2.1 (by omega) (by omega)
    obtain ⟨b1,b2,b3,_,_,_⟩:=pb.2.2.2 BO.symm.le;clear pe pb
    exact dc 0 3 (B_ (B_ (A_ ⟨a,c,rfl,rfl⟩)))
      (by rw[a1,Aa,a];omega) (a2.trans c.symm) a3 (b1.trans a.symm)
      (by rw[b2,BO,c];omega) b3
  · obtain ⟨_,_,_,a1,a2,a3⟩:=pe.2.2.2 (by omega)
    obtain ⟨b1,b2,b3,_,_,_⟩:=pb.1 (by omega);clear pe pb
    exact dc 1 0 (B_ (B_ (B_ ⟨a,c,rfl,rfl⟩))) (a1.trans a.symm)
      (by rw[a2,Aa,c];omega) a3 (by rw[b1,BO,a]) (b2.trans c.symm) b3
 rcases UZ with g|g|g|g
 · exact ⟨0,Zl 0 (n-1) n (by dsimp[yC];omega) (one_mul n)
     (A_ ⟨rfl,rfl,g⟩)⟩
 · exact ⟨1,Zl 1 (2*n-1) (2*n) (by dsimp[yC];omega) rfl
     (B_ (A_ ⟨rfl,rfl,g⟩))⟩
 · exact ⟨2,Zl 2 (3*n-1) (3*n) (by dsimp[yC];omega) rfl
     (B_ (B_ (A_ ⟨rfl,rfl,g⟩)))⟩
 · exact ⟨3,Zl 3 (4*n-1) 0 (by dsimp[yC,za];omega) (zero_mul n)
     (B_ (B_ (B_ ⟨rfl,rfl,g⟩)))⟩
private lemma vS {n : ℕ} (hn : 3 ≤ n) (Yq : 1 ≤ n) (cb cw : qB n)
 (UI : cb.1.1.1 = cw.1.1.1) (UF : cb.1.2.1.1 = cw.1.2.1.1)
 (hd : (cb.1.2.2.1 + 1) % 4 = cw.1.2.2.1 ∨ (cw.1.2.2.1 + 1) % 4 = cb.1.2.2.1)
 (YE : (cb.1.2.1.1 = 0 ∧ 1 ≤ cb.1.1.1 ∧ cb.1.1.1 < n) ∨
  (cb.1.1.1 = n ∧ 1 ≤ cb.1.2.1.1 ∧ cb.1.2.1.1 < n) ∨
  (cb.1.2.1.1 = n ∧ 1 ≤ cb.1.1.1 ∧ cb.1.1.1 < n) ∨
  (cb.1.1.1 = 0 ∧ 1 ≤ cb.1.2.1.1 ∧ cb.1.2.1.1 < n)) :
 ∃ k : xn n, s(qA cb, qA cw) = s(qA (q8 Yq (xL hn k)).2, qA (q3 hn k)) ∨ s(qA cb, qA cw) =
  s(qA (q3 hn k), qA (q8 Yq (q4 hn k)).1) := by
 have AZ:=cb.1.2.2.2;have Dt:=cw.1.2.2.2;set u:=cb.1.1.1;set v:=cb.1.2.1.1
 have Yr : ∀ (x y : qB n),
  x.1.1.1=y.1.1.1 → x.1.2.1.1=y.1.2.1.1 → x.1.2.2.1=y.1.2.2.1 → x=y :=
  fun _ _ a c d=>s_ (p_ (f_ a) (p_ (f_ c) (f_ d)))
 have zS : ∀ {x y p q : qB n},
  ((x.1.1.1=p.1.1.1∧x.1.2.1.1=p.1.2.1.1∧x.1.2.2.1=p.1.2.2.1 ∧
   y.1.1.1=q.1.1.1∧y.1.2.1.1=q.1.2.1.1∧y.1.2.2.1=q.1.2.2.1) ∨
   (x.1.1.1=q.1.1.1∧x.1.2.1.1=q.1.2.1.1∧x.1.2.2.1=q.1.2.2.1 ∧
    y.1.1.1=p.1.1.1∧y.1.2.1.1=p.1.2.1.1∧y.1.2.2.1=p.1.2.2.1)) →
  s(qA x,qA y)=s(qA p,qA q):=by
  rintro x y p q (⟨a1,a2,a3,b1,b2,b3⟩ | ⟨a1,a2,a3,b1,b2,b3⟩)
  · rw[Yr x p a1 a2 a3,Yr y q b1 b2 b3]
  · rw[Yr x q a1 a2 a3,Yr y p b1 b2 b3,xg]
 have ⟨k,Gt⟩ : ∃ k : xn n, (v=0∧1 ≤ u∧u < n∧k.1/(n-1)=0∧k.1 % (n-1)=u-1) ∨
  (u=n∧1 ≤ v∧v < n∧k.1/(n-1)=1∧k.1 % (n-1)=v-1) ∨
  (v=n∧1 ≤ u∧u < n∧k.1/(n-1)=2∧k.1 % (n-1)=n-1-u) ∨
  (u=0∧1 ≤ v∧v < n∧k.1/(n-1)=3∧k.1 % (n-1)=n-1-v):=by
  have Ze : ∀ (s r:ℕ) (hs : s<4) (hr : r < n-1),
   let k : xn n:=⟨r+(n-1)*s,by
    have:=Nat.mul_le_mul_left (n-1) (show s≤3 by omega);omega⟩
   k.1/(n-1)=s∧k.1 % (n-1)=r:=fun s r _ hr =>
   ⟨by dsimp;rw[Nat.add_mul_div_left _ _ (by omega),div_eq_of_lt hr,zero_add],
    by dsimp;rw[Nat.add_mul_mod_self_left,o_ hr]⟩
  rcases YE with ⟨e,p,q⟩|⟨e,p,q⟩|⟨e,p,q⟩|⟨e,p,q⟩
  · exact ⟨_,A_ ⟨e,p,q,Ze 0 (u-1) (by omega) (by omega)⟩⟩
  · exact ⟨_,B_ (A_ ⟨e,p,q,Ze 1 (v-1) (by omega) (by omega)⟩)⟩
  · exact ⟨_,B_ (B_ (A_ ⟨e,p,q,Ze 2 (n-1-u) (by omega) (by omega)⟩))⟩
  · exact ⟨_,B_ (B_ (B_ ⟨e,p,q,Ze 3 (n-1-v) (by omega) (by omega)⟩))⟩
 refine ⟨k,?_⟩
 obtain ⟨c1,c2,c3,_⟩:=ku hn Yq k;set sk:=k.1/(n-1);set rk:=k.1 % (n-1)
 set x1:=(q8 Yq (xL hn k)).2;set x2:=q3 hn k;set x3:=(q8 Yq (q4 hn k)).1
 clear_value sk rk x1 x2 x3;clear YE;have sd : ∀ (d1 d2 d3 dw:ℕ),
  ((dw=3∧d1=2∧d2=1∧d3=0)∨(dw=0∧d1=3∧d2=2∧d3=1) ∨
   (dw=1∧d1=0∧d2=3∧d3=2)∨(dw=2∧d1=1∧d2=0∧d3=3)) →
  cb.1.2.2.1≠dw → cw.1.2.2.1≠dw → x1.1.1.1=u → x1.1.2.1.1=v → x1.1.2.2.1=d1 →
  x2.1.1.1=u → x2.1.2.1.1=v → x2.1.2.2.1=d2 →
  x3.1.1.1=u → x3.1.2.1.1=v → x3.1.2.2.1=d3 → s(qA cb,qA cw)=s(qA x1,qA x2) ∨
  s(qA cb,qA cw)=s(qA x2,qA x3) :=
  fun d1 d2 d3 dw h4 nb nw a1 a2 a3 b1 b2 b3 f1 f2 f3=>by
   have QC : ((cb.1.2.2.1=d1∧cw.1.2.2.1=d2)∨(cb.1.2.2.1=d2∧cw.1.2.2.1=d1)) ∨
    ((cb.1.2.2.1=d2∧cw.1.2.2.1=d3)∨(cb.1.2.2.1=d3∧cw.1.2.2.1=d2)):=by
    have p4 : cb.1.2.2.1<4∧cw.1.2.2.1<4:=⟨cb.1.2.2.2,cw.1.2.2.2⟩
    generalize cb.1.2.2.1 = da at p4 hd nb ⊢
    generalize cw.1.2.2.1 = dc at p4 hd nw ⊢
    clear * - p4 hd nb nw h4
    rcases h4 with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ |
     ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩<;>omega
   exact QC.imp
    (fun j=>zS (j.imp
     (fun m=>⟨a1.symm,a2.symm,m.1.trans a3.symm,
      UI.symm.trans b1.symm,UF.symm.trans b2.symm,m.2.trans b3.symm⟩)
     (fun m=>⟨b1.symm,b2.symm,m.1.trans b3.symm,
      UI.symm.trans a1.symm,UF.symm.trans a2.symm,m.2.trans a3.symm⟩)))
    (fun j=>zS (j.imp
     (fun m=>⟨b1.symm,b2.symm,m.1.trans b3.symm,
      UI.symm.trans f1.symm,UF.symm.trans f2.symm,m.2.trans f3.symm⟩)
     (fun m=>⟨f1.symm,f2.symm,m.1.trans f3.symm,
      UI.symm.trans b1.symm,UF.symm.trans b2.symm,m.2.trans b3.symm⟩)))
 rcases Gt with ⟨e,p,q,g1,g2⟩|⟨e,p,q,g1,g2⟩ |
  ⟨e,p,q,g1,g2⟩ | ⟨e,p,q,g1,g2⟩<;>rw[g1,g2] at c1 c2 c3 <;>
  [simp only[zero_add,Nat.reduceMod,↓reduceIte] at c1 c2 c3;
   simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at c1 c2 c3;
   simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at c1 c2 c3;
   simp only[Nat.reduceEqDiff,Nat.reduceAdd,Nat.reduceMod,↓reduceIte] at c1 c2 c3] <;>
  (rcases c1 with ⟨a1,a2,a3⟩;rcases c2 with ⟨b1,b2,b3⟩;rcases c3 with ⟨f1,f2,f3⟩)
 · have z:=Nat.sub_add_cancel p;exact sd 2 1 0 3 (A_ ⟨rfl,rfl,rfl,rfl⟩)
     (fun f=>cb.2.2.2.2 ⟨e,f⟩) (fun f=>cw.2.2.2.2 ⟨UF.symm.trans e,f⟩)
     (a1.trans z) (a2.trans e.symm) a3 (b1.trans z) (b2.trans e.symm) b3
     (f1.trans z) (f2.trans e.symm) f3
 · have z:=Nat.sub_add_cancel p;exact sd 3 2 1 0 (B_ (A_ ⟨rfl,rfl,rfl,rfl⟩))
     (fun f=>cb.2.1 ⟨e,f⟩) (fun f=>cw.2.1 ⟨UI.symm.trans e,f⟩)
     (a1.trans e.symm) (a2.trans z) a3 (b1.trans e.symm) (b2.trans z) b3
     (f1.trans e.symm) (f2.trans z) f3
 · have z : n-1 - (n-1-u)=u:=Nat.sub_sub_self (Nat.le_sub_one_of_lt q)
   exact sd 0 3 2 1 (B_ (B_ (A_ ⟨rfl,rfl,rfl,rfl⟩)))
     (fun f=>cb.2.2.1 ⟨e,f⟩) (fun f=>cw.2.2.1 ⟨UF.symm.trans e,f⟩)
     (a1.trans z) (a2.trans e.symm) a3 (b1.trans z) (b2.trans e.symm) b3
     (f1.trans z) (f2.trans e.symm) f3
 · have z : n-1 - (n-1-v)=v:=Nat.sub_sub_self (Nat.le_sub_one_of_lt q)
   exact sd 1 0 3 2 (B_ (B_ (B_ ⟨rfl,rfl,rfl,rfl⟩)))
     (fun f=>cb.2.2.2.1 ⟨e,f⟩) (fun f=>cw.2.2.2.1 ⟨UI.symm.trans e,f⟩)
     (a1.trans e.symm) (a2.trans z) a3 (b1.trans e.symm) (b2.trans z) b3
     (f1.trans e.symm) (f2.trans z) f3
private lemma vT {n : ℕ} (hn : 3 ≤ n) :
 let Yq : 1 ≤ n := by omega
 (∀ (M : D_ n) (s : Fin 4), qN Yq M.1 ⟨s.1*n+(n-1),by
  have : s.1*n≤3*n:=M_ n (by omega);omega⟩ =
  qN Yq M.1 ⟨((s.1+1) % 4)*n,by
   have : ((s.1+1) % 4)*n≤3*n:=M_ n (by omega);omega⟩) ∧
 (∀ (M : D_ n) (k : xn n), if xI hn k ∈ M.1 then qN Yq M.1 (xL hn k)=k.1 % 2 ∧
  qN Yq M.1 (q4 hn k)=1 - k.1 % 2
  else qN Yq M.1 (q4 hn k)=qN Yq M.1 (xL hn k)) ∧
 (∀ (Ve Vf : D_ n), q5 hn Ve=q5 hn Vf → xB hn Ve=xB hn Vf →
  (∀ t : xp n,qN Yq Ve.1 t=qN Yq Vf.1 t) → ∀ b : q2 n,b ∉ univ.image (xM hn) ∨
   (∃ p,xM hn p=b∧p ∉ q5 hn Ve) →
   qH Ve b.1=qH Vf b.1):=by
 intro Yq;refine ⟨(vP hn Yq).1,(vP hn Yq).2,?_⟩
 intro Ve Vf _ _ BS b Ah;let yC : Fin 4 → xp n:=fun s =>
  ⟨s.1*n+(n-1),by have : s.1*n≤3*n:=M_ n (by omega);omega⟩
 let yJ : Fin 4 → xp n:=fun s=>⟨((s.1+1) % 4)*n,by
  have : ((s.1+1) % 4)*n≤3*n:=M_ n (by omega);omega⟩
 have kT:=vO hn Yq;have yj:=vN hn Yq
 have yZ : ∀ t : xp n,xF Yq t ∈ Ve.1 ↔ xF Yq t ∈ Vf.1:=fun t=>by
  have hb:=BS t;dsimp only[qN] at hb
  by_cases h1 : xF Yq t ∈ Ve.1<;>by_cases h2 : xF Yq t ∈ Vf.1 <;>
   simp only[h1,h2,↓reduceIte] at hb ⊢<;>(cases g : zO t<;>rw[g] at hb<;>cases hb)
 set w:=qH Ve b.1;have ⟨wp,DR⟩ : qI b.1.1 w.1∧s(qA b.1.1,qA w.1) ∈ Ve.1:=zB Ve b.1
 have ZV : qQ w.1=false:=e_ fun Uz=>by
  obtain ⟨k,Ug,AA⟩:=(jE hn b.1.1 w.1 b.2 Uz).mp wp;have Ua : k.1 % 2=0:=by
   have:=(xK hn k).1;rw[← Ug,b.1.2] at this;omega
  let p : xo n:=⟨k.1/2,by omega⟩
  have yQ : k=⟨2*p.1,by omega⟩:=f_ (by dsimp[p];omega)
  have FC : xM hn p=b:=s_ (s_ (by dsimp[xM];rw[← yQ,Ug]))
  have Dm : p ∈ q5 hn Ve:=n_ ⟨w_ _,by
   dsimp only[xI];rwa [← yQ,← Ug,← AA]⟩
  exact Ah.elim (fun h=>h (FC▸X_ _ (w_ p)))
   fun ⟨p',e,CM⟩ => CM (jZ hn (e.trans FC.symm)▸Dm)
 refine ((xQ Vf b.1 w).mpr ?_).symm
 set cb : qB n:=b.1.1;set cw : qB n:=w.1
 have AL : s(qA cb,qA cw) ∈ Ve.1:=DR
 have Cj : (cb.1.1.1=cw.1.1.1∧cb.1.2.1.1=cw.1.2.1.1 ∧
  ((cb.1.2.2.1+1) % 4=cw.1.2.2.1∨(cw.1.2.2.1+1) % 4=cb.1.2.2.1)) ∨
  (cb.1.2.1.1=cw.1.2.1.1∧((cb.1.2.2.1=0∧cw.1.2.2.1=2∧cw.1.1.1=cb.1.1.1+1) ∨
   (cw.1.2.2.1=0∧cb.1.2.2.1=2∧cb.1.1.1=cw.1.1.1+1))) ∨
  (cb.1.1.1=cw.1.1.1∧((cb.1.2.2.1=1∧cw.1.2.2.1=3∧cw.1.2.1.1=cb.1.2.1.1+1) ∨
   (cw.1.2.2.1=1∧cb.1.2.2.1=3∧cb.1.2.1.1=cw.1.2.1.1+1))):=by
  have g : qI cb cw:=wp;dsimp only[qI] at g;simp only[ext_iff] at g;exact g
 change s(qA cb,qA cw) ∈ Vf.1;have Ez:=cb.1.1.2;have Em:=cb.1.2.1.2;have AZ:=cb.1.2.2.2
 have hwu:=cw.1.1.2;have hwv:=cw.1.2.1.2;have Dt:=cw.1.2.2.2
 have FJ : cb.1.1.1=0∨cb.1.1.1=n∨cb.1.2.1.1=0∨cb.1.2.1.1=n:=by
  have g:=mt (q7 cb).mpr (b_ b.2);by_contra f
  exact g ⟨by omega,by omega,by omega,by omega⟩
 have Bz : cw.1.1.1=0∨cw.1.1.1=n∨cw.1.2.1.1=0∨cw.1.2.1.1=n:=by
  have g:=mt (q7 cw).mpr (b_ ZV);by_contra f
  exact g ⟨by omega,by omega,by omega,by omega⟩
 clear_value cb cw;clear DR wp Ah BS ZV b w;have Yr : ∀ (x y : qB n),
  x.1.1.1=y.1.1.1 → x.1.2.1.1=y.1.2.1.1 → x.1.2.2.1=y.1.2.2.1 → x=y :=
  fun _ _ a c d=>s_ (p_ (f_ a) (p_ (f_ c) (f_ d)))
 have zS : ∀ {x y p q : qB n},
  ((x.1.1.1=p.1.1.1∧x.1.2.1.1=p.1.2.1.1∧x.1.2.2.1=p.1.2.2.1 ∧
   y.1.1.1=q.1.1.1∧y.1.2.1.1=q.1.2.1.1∧y.1.2.2.1=q.1.2.2.1) ∨
   (x.1.1.1=q.1.1.1∧x.1.2.1.1=q.1.2.1.1∧x.1.2.2.1=q.1.2.2.1 ∧
    y.1.1.1=p.1.1.1∧y.1.2.1.1=p.1.2.1.1∧y.1.2.2.1=p.1.2.2.1)) →
  s(qA x,qA y)=s(qA p,qA q):=by
  rintro x y p q (⟨a1,a2,a3,b1,b2,b3⟩ | ⟨a1,a2,a3,b1,b2,b3⟩)
  · rw[Yr x p a1 a2 a3,Yr y q b1 b2 b3]
  · rw[Yr x q a1 a2 a3,Yr y p b1 b2 b3,xg]
 have yX : ∀ t : xp n, s(qA cb,qA cw)=xF Yq t → s(qA cb,qA cw) ∈ Vf.1:=fun t he =>
  Eq.mpr (c_ (· ∈ Vf.1) he) ((yZ t).mp (Eq.mp (c_ (· ∈ Ve.1) he) AL))
 rcases Cj with ⟨UI,UF,hd⟩|⟨UF,h⟩|⟨UI,h⟩
 · set u:=cb.1.1.1;set v:=cb.1.2.1.1
   by_cases UZ : (u=n∧v=0)∨(u=n∧v=n)∨(u=0∧v=n)∨(u=0∧v=0)
   · obtain ⟨s,he⟩:=vQ hn Yq cb cw UI UF hd UZ
     exact Eq.mpr (c_ (· ∈ Vf.1) he) ((kT Vf s).1.mpr
       (mt (yZ _).mpr ((kT Ve s).1.mp (Eq.mp (c_ (· ∈ Ve.1) he) AL))))
   · obtain ⟨k,he | he⟩:=vS hn Yq cb cw UI UF hd (by omega)
     · exact Eq.mpr (c_ (· ∈ Vf.1) he) ((yj Vf k).2.2.1.mpr
         (mt (yZ _).mpr ((yj Ve k).2.2.1.mp (Eq.mp (c_ (· ∈ Ve.1) he) AL))))
     · exact Eq.mpr (c_ (· ∈ Vf.1) he) ((yj Vf k).2.2.2.mpr
         (mt (yZ _).mpr ((yj Ve k).2.2.2.mp (Eq.mp (c_ (· ∈ Ve.1) he) AL))))
 · have hh : ∀ (x y : qB n) (hx : x.1.1.1 < n),
       x.1.2.1.1=y.1.2.1.1 → (x.1.2.1.1=0∨x.1.2.1.1=n) →
       x.1.2.2.1=0 → y.1.2.2.1=2 → y.1.1.1=x.1.1.1+1 →
       ∃ t : xp n,s(qA x,qA y)=xF Yq t:=by
     clear yj kT yZ yX AL FJ Bz UF h;rintro x y hx ev (g | g) d1 d2 eu
     · refine ⟨⟨x.1.1.1,by omega⟩,zS (A_ ?_)⟩
       obtain ⟨a1,a2,a3,b1,b2,b3⟩:=(kt Yq ⟨x.1.1.1,by omega⟩).1 hx;dsimp only at a1 b1
       exact ⟨a1.symm,g.trans a2.symm,d1.trans a3.symm,
         eu.trans b1.symm,ev.symm.trans (g.trans b2.symm),d2.trans b3.symm⟩
     · set t:=3*n-1 - x.1.1.1
       refine ⟨⟨t,by omega⟩,zS (B_ ?_)⟩
       obtain ⟨a1,a2,a3,b1,b2,b3⟩ :=
         (kt Yq ⟨t,by omega⟩).2.2.1 (by dsimp only;omega) (by dsimp only;omega)
       dsimp only at a1 b1;exact ⟨(by omega),g.trans b2.symm,d1.trans b3.symm,
         (by omega),ev.symm.trans (g.trans a2.symm),d2.trans a3.symm⟩
   have gv : cb.1.2.1.1=0∨cb.1.2.1.1=n:=by
     rcases h with ⟨_,_,_⟩|⟨_,_,_⟩<;>omega
   rcases h with ⟨d1,d2,eu⟩|⟨d1,d2,eu⟩
   · obtain ⟨t,ht⟩:=hh cb cw (by omega) UF gv d1 d2 eu;exact yX t ht
   · obtain ⟨t,ht⟩:=hh cw cb (by omega) UF.symm (UF▸gv) d1 d2 eu
     rw[xg] at ht;exact yX t ht
 · have hv : ∀ (x y : qB n) (hx : x.1.2.1.1 < n), x.1.1.1=y.1.1.1 → (x.1.1.1=0∨x.1.1.1=n) →
       x.1.2.2.1=1 → y.1.2.2.1=3 → y.1.2.1.1=x.1.2.1.1+1 →
       ∃ t : xp n,s(qA x,qA y)=xF Yq t:=by
     clear yj kT yZ yX AL FJ Bz UI h;rintro x y hx eu (g | g) d1 d2 ev
     · set t:=4*n-1 - x.1.2.1.1
       refine ⟨⟨t,by omega⟩,zS (B_ ?_)⟩
       obtain ⟨a1,a2,a3,b1,b2,b3⟩:=(kt Yq ⟨t,by omega⟩).2.2.2 (by dsimp only;omega)
       dsimp only at a2 b2;exact ⟨g.trans b1.symm,(by omega),d1.trans b3.symm,
         eu.symm.trans (g.trans a1.symm),(by omega),d2.trans a3.symm⟩
     · set t:=n+x.1.2.1.1
       refine ⟨⟨t,by omega⟩,zS (A_ ?_)⟩
       obtain ⟨a1,a2,a3,b1,b2,b3⟩ :=
         (kt Yq ⟨t,by omega⟩).2.1 (by dsimp only;omega) (by dsimp only;omega)
       dsimp only at a2 b2;exact ⟨g.trans a1.symm,(by omega),d1.trans a3.symm,
         eu.symm.trans (g.trans b1.symm),(by omega),d2.trans b3.symm⟩
   have gu : cb.1.1.1=0∨cb.1.1.1=n:=by
     rcases h with ⟨_,_,_⟩|⟨_,_,_⟩<;>omega
   rcases h with ⟨d1,d2,ev⟩|⟨d1,d2,ev⟩
   · obtain ⟨t,ht⟩:=hv cb cw (by omega) UI gu d1 d2 ev;exact yX t ht
   · obtain ⟨t,ht⟩:=hv cw cb (by omega) UI.symm (UI▸gu) d1 d2 ev
     rw[xg] at ht;exact yX t ht
private lemma jQ {n : ℕ} (hn : 3 ≤ n) (M : D_ n) :
 let Yq : 1 ≤ n := by omega
 let r:=2*(n-1);let L' : ℕ:=∑ k : xn n,qN Yq M.1 (q4 hn k)
 (q5 hn M).card=(xB hn M).card∧L' ≤ q6 Yq M.1∧q6 Yq M.1 ≤ L' + 4∧L' ≤ 2*r ∧
  (L' : ℤ) % (2*(r:ℤ))=((∑ q ∈ xB hn M,(2*(q.1:ℤ)+1)) -
   ∑ p ∈ q5 hn M,(2*(p.1:ℤ))) % (2*(r:ℤ)) ∧
  ((q5 hn M = ∅ → q6 Yq M.1=0∨q6 Yq M.1=4*n))∧((q5 hn M).Nonempty → ∀ Vf : D_ n,
   q5 hn Vf=q5 hn M → xB hn Vf=xB hn M → (∀ t : xp n,qN Yq Vf.1 t=qN Yq M.1 t)):=by
 intro Yq r L';obtain ⟨UZ,wz,_⟩:=vT hn;have hN : 4*(n-1)=2*r:=by dsimp[r];omega
 let f : xn n → ℕ:=fun k=>qN Yq M.1 (q4 hn k)
 let x8 (k : xn n) : xn n:=⟨(k.1+4*(n-1)-1) % (4*(n-1)),k_ _ (by omega)⟩
 have j7 : ∀ (K : D_ n) (k : xn n), qN Yq K.1 (xL hn k)=qN Yq K.1 (q4 hn (x8 k)):=by
  intro K k;by_cases Qu : k.1 % (n-1)=0
  · let s : Fin 4:=⟨(k.1/(n-1)+3) % 4,k_ _ (by omega)⟩
    have hq : k.1/(n-1)<4:=q_ (by have:=k.2;omega)
    have JS : (s.1+1) % 4=k.1/(n-1):=by
      change ((k.1/(n-1)+3) % 4+1) % 4=k.1/(n-1)
      rcases (by generalize k.1 / (n - 1) = q at hq ⊢;omega :
        k.1/(n-1)=0∨k.1/(n-1)=1 ∨
        k.1/(n-1)=2∨k.1/(n-1)=3) with h | h | h | h<;>rw[h]
    have h1 : xL hn k=⟨((s.1+1) % 4)*n,by
        have : ((s.1+1) % 4)*n≤3*n:=M_ n (by omega);omega⟩:=by
      apply Fin.ext;dsimp only[xL];rw[Qu,add_zero,JS]
    have h2 : q4 hn (x8 k)=⟨s.1*n+(n-1),by
        have : s.1*n≤3*n:=M_ n (by omega);omega⟩:=by
      apply Fin.ext;dsimp only[q4,x8];have Ua : k.1=(k.1/(n-1))*(n-1):=by
        have:=h_ k.1 (n-1);rw[Qu,add_zero] at this;nlinarith
      have A4 : (k.1+(4*(n-1))-1) % (4*(n-1))=s.1*(n-1)+(n-2):=by
        have h4 : k.1/(n-1)=0∨k.1/(n-1)=1 ∨
            k.1/(n-1)=2∨k.1/(n-1)=3:=by omega
        have Xx : s.1=(k.1/(n-1)+3) % 4:=rfl
        have HA : ∀ x<2*(4*(n-1)),
          x % (4*(n-1))=if x<(4*(n-1)) then x else x - (4*(n-1)):=fun x hx=>by
          by_cases g : x<(4*(n-1))
          · rw[if_pos g];exact o_ g
          · rw[if_neg g];conv_lhs=>rw[show x=(x - (4*(n-1)))+(4*(n-1)) by omega]
            rw[j_,o_ (by omega)]
        rcases h4 with h|h|h|h <;>
          (rw[h] at Ua Xx;rw[Ua,Xx,HA _ (by omega)];
           split_ifs<;>omega)
      rw[A4,mul_comm s.1,mul_add_div (by omega),
          div_eq_of_lt (show n-2 < n-1 by omega),add_zero,
          mul_add_mod,o_ (show n-2 < n-1 by omega)]
      omega
    rw[h1,h2,(UZ K s).symm]
  · congr 1;apply Fin.ext;dsimp only[xL,q4,x8]
    have Bn : 0 < k.1:=by by_contra h;exact Qu (by rw[show k.1=0 by omega,zero_mod])
    have Km : 0<(4*(n-1)):=by omega
    have hkl:=k.2;have A4 : (k.1+(4*(n-1))-1) % (4*(n-1))=k.1 - 1:=by
      rw[show k.1+(4*(n-1)) - 1=(k.1-1)+(4*(n-1)) by omega,j_, o_ (by omega)]
    rw[A4];have AU:=h_ k.1 (n-1);have Az:=k_ k.1 (z_ n (by omega))
    have Ua : k.1 - 1=(n-1)*(k.1/(n-1))+(k.1 % (n-1)-1):=by omega
    have CT : k.1 % (n-1)-1 < n - 1:=by omega
    rw[Ua,mul_add_div (by omega),div_eq_of_lt CT,add_zero, mul_add_mod,o_ CT]
    set qk:=k.1/(n-1);set rk:=k.1 % (n-1);omega
 let yP : D_ n → xn n → ℤ:=fun K k =>
  if xI hn k ∈ K.1 then (if k.1 % 2=0 then 1 else -1) else 0
 have Q0 : ∀ (K : D_ n) (k : xn n), (qN Yq K.1 (q4 hn k):ℤ) -
  (qN Yq K.1 (q4 hn (x8 k)):ℤ)=yP K k:=by
  intro K k;rw[← j7 K k];have hs:=wz K k;dsimp only[yP];split_ifs at hs ⊢ with hc Ua
  · rw[hs.1,hs.2,Ua];norm_num
  · have ho : k.1 % 2=1:=by omega
    rw[hs.1,hs.2,ho];norm_num
  · rw[hs,sub_self]
 let z6 : xn n ≃ Fin (4*(n-1)) :=
  { toFun:=x8
    invFun:=fun k=>⟨(k.1+1) % (4*(n-1)),k_ _ (by omega)⟩
    left_inv:=fun k=>f_ (by
      have hk:=k.2;dsimp only[x8];by_cases h0 : k.1=0
      · rw[h0,zero_add,o_ (show 4*(n-1) - 1<4*(n-1) by omega),
            show 4*(n-1) - 1+1=4*(n-1) by omega,mod_self]
      · rw[show k.1+4*(n-1) - 1=(k.1-1)+4*(n-1) by omega,j_,
            o_ (show k.1 - 1<4*(n-1) by omega), show k.1 - 1+1=k.1 by omega,o_ hk])
    right_inv:=fun k=>f_ (by
      have hk:=k.2;dsimp only[x8];by_cases h1 : k.1+1=4*(n-1)
      · rw[h1,mod_self,zero_add, o_ (show 4*(n-1) - 1<4*(n-1) by omega)];omega
      · rw[o_ (show k.1+1<4*(n-1) by omega),
            show k.1+1+4*(n-1) - 1=k.1+4*(n-1) by omega, j_,o_ hk]) }
 have hdS : ∀ g : xn n → ℤ, ∑ k : xn n,g k*yP M k=(∑ p ∈ q5 hn M,g ⟨2*p.1,by omega⟩) -
         (∑ q ∈ xB hn M,g ⟨2*q.1+1,by omega⟩):=by
   intro g;rw[← xh univ (fun k : xn n=>k.1 % 2=0), sub_eq_add_neg,← sum_neg_distrib]
   dsimp only[q5,xB];congr 1
   · symm;rw[sum_filter];refine sum_bij (s:=univ)
       (fun (p : Fin r) _=>(⟨2*p.1,by have:=p.2;omega⟩ : xn n))
       (fun p _=>by rw[mem_filter];exact ⟨w_ _,by dsimp only;omega⟩)
       (fun _ _ _ _ h=>f_ (by have:=xw h;dsimp only at this;omega))
       (fun k hk=>⟨⟨k.1/2,by have:=k.2;omega⟩,w_ _,
         by have:=(m_ hk).2;apply Fin.ext;dsimp only at this ⊢;omega⟩)
       fun p _=>by
         dsimp only[yP];by_cases h : xI hn ⟨2*p.1,by have:=p.2;omega⟩ ∈ M.1
         · rw[if_pos h,if_pos h,if_pos (Nat.mul_mod_right 2 p.1),mul_one]
         · rw[if_neg h,if_neg h,mul_zero]
   · symm;rw[sum_filter];refine sum_bij (s:=univ)
       (fun (q : Fin r) _=>(⟨2*q.1+1,by have:=q.2;omega⟩ : xn n))
       (fun q _=>by rw[mem_filter];exact ⟨w_ _,by dsimp only;omega⟩)
       (fun _ _ _ _ h=>f_ (by have:=xw h;dsimp only at this;omega))
       (fun k hk=>⟨⟨k.1/2,by have:=k.2;omega⟩,w_ _,
         by have:=(m_ hk).2;apply Fin.ext;dsimp only at this ⊢;omega⟩)
       fun q _=>by
         dsimp only[yP];by_cases h : xI hn ⟨2*q.1+1,by have:=q.2;omega⟩ ∈ M.1
         · rw[if_pos h,if_pos h,if_neg (by omega),mul_neg,mul_one]
         · rw[if_neg h,if_neg h];ring
 have hcE : (q5 hn M).card=(xB hn M).card:=by
  have h0 : ∑ k : xn n,(1:ℤ)*yP M k=0:=by
   simp_rw [one_mul,← Q0 M,qd];have he : (∑ k : xn n,(f (x8 k):ℤ)) = ∑ k : xn n, (f k:ℤ) :=
    sum_comp z6 fun k=>(f k:ℤ)
   rw[he,sub_self]
  rw[hdS (fun _=>1)] at h0;simp only[xy,mul_one] at h0;omega
 have hPi : Injective (q4 hn):=by
  intro WE WF h;have hv:=xw h;dsimp only[q4] at hv;have r1:=k_ WE.1 (z_ n (by omega))
  have r2:=k_ WF.1 (z_ n (by omega));have hq : WE.1/(n-1)=WF.1/(n-1):=by
    by_contra Ys
    rcases lt_or_gt_of_ne Ys with AJ|Bg
    · have h1:=M_ n (Nat.succ_le_of_lt AJ);rw[Nat.succ_mul] at h1;omega
    · have h1:=M_ n (Nat.succ_le_of_lt Bg);rw[Nat.succ_mul] at h1;omega
  have hr : WE.1 % (n-1)=WF.1 % (n-1):=by rw[hq] at hv;omega
  exact f_ (by
   rw[← h_ WE.1 (n-1),← h_ WF.1 (n-1),hq,hr])
 have kO : q6 Yq M.1=L' + ∑ s : Fin 4,qN Yq M.1 ⟨s.1*n,by
  have : s.1*n≤3*n:=M_ n (by omega);omega⟩:=by
  let P : Finset (xp n):=univ.image (q4 hn)
  let C : Finset (xp n):=univ.image fun s : Fin 4=>(⟨s.1*n,by
   have : s.1*n≤3*n:=M_ n (by omega);omega⟩ : xp n)
  have Zz : Disjoint P C:=disjoint_left.mpr fun t hP hC=>by
   rcases i_ hP with ⟨k,_,rfl⟩;rcases i_ hC with ⟨s,_,he⟩;have hv:=xw he;dsimp only[q4] at hv
   have hr:=k_ k.1 (z_ n (by omega));have : (s.1*n) % n=0:=Nat.mul_mod_left s.1 n
   have h2 : ((k.1/(n-1))*n+(k.1 % (n-1)+1)) % n=k.1 % (n-1)+1:=by
    rw[mul_comm,mul_add_mod,o_ (by omega)]
   have UF : s.1*n=k.1/(n-1)*n+(k.1 % (n-1)+1):=by omega
   rw[UF,h2] at this;omega
  have yy : P ∪ C=univ:=eq_univ_of_card _ (by
   rw[card_union_of_disjoint Zz, xk _ hPi, xk _ fun s₁ s₂ h =>
    f_ (by have:=xw h;dsimp at this;nlinarith),
    card_univ,card_univ,qo,qo, qo]
   omega)
  dsimp only[q6,L'];rw[← yy,sum_union Zz, sum_image fun _ _ _ _ h=>hPi h,
   sum_image fun s₁ _ s₂ _ h=>f_ (by have:=xw h;dsimp at this;nlinarith)]
 have KJ : L' ≤ q6 Yq M.1:=by rw[kO];omega
 have hdL : q6 Yq M.1 ≤ L' + 4:=by
  rw[kO];have : ∑ s : Fin 4,qN Yq M.1 ⟨s.1*n,by
   have : s.1*n≤3*n:=M_ n (by omega);omega⟩ ≤ ∑ _ : Fin 4,1 :=
   L_ fun s _=>jY Yq M.1 _
  simp only[sum_const,card_univ,qo,qb,mul_one] at this;omega
 have K7 : L' ≤ 2*r:=by
  have : L' ≤ ∑ _ : xn n,1:=L_ fun k _=>jY Yq M.1 _
  simp only[sum_const,card_univ,qo,qb,mul_one] at this;omega
 have Jz : (L' : ℤ) % (2*(r:ℤ))=((∑ q ∈ xB hn M,(2*(q.1:ℤ)+1)) -
  ∑ p ∈ q5 hn M,(2*(p.1:ℤ))) % (2*(r:ℤ)):=by
  have VI : (∑ k : xn n,(k.1:ℤ)*yP M k) =
   -(L' : ℤ)+((4*(n-1)):ℤ)*(f ⟨4*(n-1)-1,by omega⟩ : ℤ):=by
   simp_rw [← Q0 M,mul_sub,qd];have Au : (∑ k : xn n,(k.1:ℤ)*(f (x8 k):ℤ)) =
    ∑ j : xn n,(((z6.symm j).1:ℤ)*(f j:ℤ)):=by
    rw[← sum_comp z6.symm];exact C_ fun j _=>c_ (fun z=>((z6.symm j).1:ℤ)*(f z:ℤ))
     (z6.apply_symm_apply j)
   have Km : 1<(4*(n-1)):=by omega
   dsimp only[f] at Au ⊢
   rw[Au,← qd];have ZF : ∀ j : xn n, ((j.1:ℤ)*(qN Yq M.1 (q4 hn j):ℤ) -
    ((z6.symm j).1:ℤ)*(qN Yq M.1 (q4 hn j):ℤ)) =
    -(qN Yq M.1 (q4 hn j):ℤ)+(if j=⟨4*(n-1)-1,
     by omega⟩ then ((4*(n-1)):ℤ)*(qN Yq M.1 (q4 hn j):ℤ)
     else 0):=by
    intro j;have ZP : (z6.symm j).1=(j.1+1) % (4*(n-1)):=rfl
    rw[ZP];have:=j.2
    by_cases hl : j.1+1=(4*(n-1))
    · have BH : j=⟨4*(n-1)-1,by omega⟩:=f_ (by dsimp only;omega)
      rw[if_pos BH,hl,mod_self,cast_zero, show (j.1:ℤ)=((4*(n-1)):ℤ)-1 by omega]
      ring
    · have hjne : j≠⟨4*(n-1)-1,by omega⟩:=fun h=>hl (by
        have:=xw h;dsimp only at this;omega)
      rw[if_neg hjne,o_ (by omega),Nat.cast_add,Nat.cast_one];ring
   simp_rw [ZF];simp only[qc,sum_neg_distrib,sum_ite_eq', mem_univ,↓reduceIte]
   dsimp only[L',f];push_cast;ring
  have h2:=hdS fun k=>(k.1:ℤ);rw[VI] at h2
  have Js : ((4*(n-1)):ℤ)=2*(r:ℤ):=by exact_mod_cast hN
  have Yu : (L' : ℤ)=((∑ q ∈ xB hn M,(2*(q.1:ℤ)+1)) - ∑ p ∈ q5 hn M,(2*(p.1:ℤ))) +
   (f ⟨4*(n-1)-1,by omega⟩ : ℤ)*(2*(r:ℤ)):=by
   simp only[Nat.cast_add,Nat.cast_mul,cast_ofNat,Nat.cast_one] at h2;rw[Js] at h2;linarith
  rw[Yu,Int.add_mul_emod_self_right]
 have yk : q5 hn M = ∅ → q6 Yq M.1=0∨q6 Yq M.1=4*n:=by
  intro Bv;have E9 : xB hn M = ∅:=card_eq_zero.mp (hcE.symm.trans (card_eq_zero.mpr Bv))
  have Ff : ∀ k : xn n,yP M k=0:=by
   intro k;dsimp only[yP];split_ifs with hc Ua
   · exfalso
     have : (⟨k.1/2,by have:=k.2;omega⟩ : Fin r) ∈ q5 hn M:=n_ ⟨w_ _,by
         convert hc using 2;exact f_ (by dsimp;omega)⟩
     rw[Bv] at this;exact notMem_empty _ this
   · exfalso
     have : (⟨k.1/2,by have:=k.2;omega⟩ : Fin r) ∈ xB hn M:=n_ ⟨w_ _,by
         convert hc using 2;exact f_ (by dsimp;omega)⟩
     rw[E9] at this;exact notMem_empty _ this
   · rfl
  have QX : ∀ m:ℕ,(hm : m<(4*(n-1))) → f ⟨m,hm⟩ = f ⟨0,by omega⟩:=by
    intro m;induction m with
    | zero=>intro _;rfl
    | succ m ih =>
        intro hm;have hj:=Q0 M ⟨m+1,hm⟩;rw[Ff] at hj
        have A4 : x8 ⟨m+1,hm⟩ = ⟨m,by omega⟩:=f_ (by
          dsimp[x8];rw[show m+1+(4*(n-1)) - 1=m+(4*(n-1)) by omega,j_,
            o_ (by omega)])
        rw[A4] at hj;have : f ⟨m+1,hm⟩ = f ⟨m,by omega⟩:=by dsimp[f];omega
        exact this.trans (ih (by omega))
  have ZO : ∀ s : Fin 4, qN Yq M.1 ⟨s.1*n,by
   have : s.1*n≤3*n:=M_ n (by omega);
   omega⟩ = f ⟨0,by omega⟩:=by
   intro s;let k : xn n:=⟨s.1*(n-1),by
    have:=M_ (n-1) (show s.1≤3 by omega);omega⟩
   have A4 : xL hn k=⟨s.1*n,by
    have : s.1*n≤3*n :=
    M_ n (by omega);omega⟩:=f_ (by
    dsimp[xL,k];rw[mul_comm s.1,Nat.mul_div_right _ (by omega),Nat.mul_mod_right,add_zero])
   rw[← A4,j7 M k];exact QX _ _
  have Xp : q6 Yq M.1=4*n*f ⟨0,by omega⟩:=by
    rw[kO,show L' = ∑ _ : xn n,f ⟨0,by omega⟩ from
        C_ fun k _=>QX k.1 k.2,
      C_ fun s _=>ZO s]
    simp only[sum_const,card_univ,qo,qb];rw[← add_mul,show 4*(n-1)+4=4*n by omega]
  let kz0 : xn n:=⟨0,Nat.mul_pos (Nat.succ_pos 3) (Nat.sub_pos_of_lt (by omega))⟩
  have:=jY Yq M.1 (q4 hn kz0);dsimp only[f] at Xp;change _=4*n*qN Yq M.1 (q4 hn kz0) at Xp
  rcases (by omega : qN Yq M.1 (q4 hn kz0)=0 ∨
      qN Yq M.1 (q4 hn kz0)=1) with g | g<;>(rw[g] at Xp;omega)
 have yL : (q5 hn M).Nonempty → ∀ Vf : D_ n, q5 hn Vf=q5 hn M → xB hn Vf=xB hn M →
  ∀ t : xp n,qN Yq Vf.1 t=qN Yq M.1 t:=by
  rintro ⟨WH,hp₀⟩ Vf Bv E9;have VY : ∀ k : xn n,yP Vf k=yP M k:=by
   intro k;dsimp only[yP];have yE : xI hn k ∈ Vf.1 ↔ xI hn k ∈ M.1:=by
    by_cases Ua : k.1 % 2=0
    · let p : Fin r:=⟨k.1/2,by have:=k.2;omega⟩
      have yQ : k=⟨2*p.1,by have:=p.2;dsimp[r] at this;omega⟩:=f_ (by dsimp[p];omega)
      have : p ∈ q5 hn Vf ↔ p ∈ q5 hn M:=by rw[Bv]
      simpa only[q5,xx,← yQ] using this
    · let q : Fin r:=⟨k.1/2,by have:=k.2;omega⟩
      have yQ : k=⟨2*q.1+1,by have:=q.2;dsimp[r] at this;omega⟩:=f_ (by dsimp[q];omega)
      have : q ∈ xB hn Vf ↔ q ∈ xB hn M:=by rw[E9]
      simpa only[xB,xx,← yQ] using this
   by_cases hc : xI hn k ∈ M.1
   · rw[if_pos (yE.mpr hc),if_pos hc]
   · rw[if_neg (mt yE.mp hc),if_neg hc]
  let WD : xn n:=⟨2*WH.1,by omega⟩
  have Ke : qN Yq Vf.1 (q4 hn WD)=qN Yq M.1 (q4 hn WD):=by
   have DR : xI hn WD ∈ M.1:=(m_ hp₀).2
   have CF : xI hn WD ∈ Vf.1:=(m_ (show WH ∈ q5 hn Vf by rwa [Bv])).2
   have s1:=wz M WD;rw[if_pos DR] at s1;have s2:=wz Vf WD;rw[if_pos CF] at s2;rw[s2.2,s1.2]
  have XU : ∀ d:ℕ, qN Yq Vf.1 (q4 hn ⟨(WD.1+d) % (4*(n-1)),k_ _ (by omega)⟩) =
        qN Yq M.1 (q4 hn ⟨(WD.1+d) % (4*(n-1)),k_ _ (by omega)⟩):=by
    intro d;induction d with
    | zero =>
        have : (⟨(WD.1+0) % (4*(n-1)), k_ _ (by omega)⟩ : xn n)=WD:=f_ (o_ WD.2)
        rw[this];exact Ke
    | succ d ih =>
        set x:=(WD.1+d) % (4*(n-1));have hx : x<(4*(n-1)):=k_ _ (by omega)
        let kn : xn n:=⟨(WD.1+(d+1)) % (4*(n-1)),k_ _ (by omega)⟩
        have KS : x8 kn=⟨x,hx⟩:=by
          apply Fin.ext;dsimp only[x8,kn]
          have h1 : (WD.1+(d+1)) % (4*(n-1))=(x+1) % (4*(n-1)):=by
            rw[show WD.1+(d+1)=(WD.1+d)+1 by omega,Nat.add_mod,
                o_ (show 1<(4*(n-1)) by omega)]
          rw[h1];by_cases AI : x+1=(4*(n-1))
          · rw[AI,mod_self,zero_add,o_ (by omega)];omega
          · rw[o_ (show x+1<4*(n-1) by omega),
                show x+1+(4*(n-1)) - 1=x+(4*(n-1)) by omega, j_,o_ hx]
        have j1:=Q0 M kn;have j2:=Q0 Vf kn;rw[VY kn,KS] at j2;rw[KS] at j1
        have hi : (qN Yq Vf.1 (q4 hn ⟨x,hx⟩):ℤ) =
            (qN Yq M.1 (q4 hn ⟨x,hx⟩):ℤ):=by exact_mod_cast ih
        have : (qN Yq Vf.1 (q4 hn kn):ℤ)=(qN Yq M.1 (q4 hn kn):ℤ):=by linarith
        exact_mod_cast this
  have Q4 : ∀ k : xn n, qN Yq Vf.1 (q4 hn k)=qN Yq M.1 (q4 hn k):=by
   intro k;have h:=XU (k.1+(4*(n-1)) - WD.1)
   have he : (⟨(WD.1+(k.1+(4*(n-1)) - WD.1)) % (4*(n-1)),
    k_ _ (by omega)⟩ : xn n)=k :=
    f_ (by
     have:=WD.2;dsimp only
     rw[show WD.1+(k.1+(4*(n-1)) - WD.1)=k.1+(4*(n-1)) by omega, j_,o_ k.2])
   rwa [he] at h
  intro t;by_cases Qu : t.1 % n=0
  · let s : Fin 4:=⟨t.1/n,q_ (by have:=t.2;omega)⟩
    have Dg : t=⟨s.1*n,by
        have : s.1*n≤3*n:=M_ n (by omega);omega⟩:=f_ (by
      dsimp[s];have:=h_ t.1 n;rw[Qu,add_zero] at this;nlinarith)
    let k : xn n:=⟨s.1*(n-1),by
      have:=M_ (n-1) (show s.1≤3 by omega);omega⟩
    have A4 : xL hn k=t:=f_ (by
      rw[Dg];dsimp[xL,k]
      rw[mul_comm s.1,Nat.mul_div_right _ (by omega),Nat.mul_mod_right,add_zero])
    rw[← A4,j7 Vf k,j7 M k,Q4]
  · have hq : t.1/n<4:=q_ (by have:=t.2;omega)
    have hr : t.1 % n < n:=k_ _ (by omega)
    let k : xn n:=⟨(t.1/n)*(n-1)+(t.1 % n-1),by
      have:=M_ (n-1) (show t.1/n≤3 by omega);omega⟩
    have A4 : q4 hn k=t:=f_ (by
      dsimp[q4,k];rw[mul_comm (t.1/n),mul_add_div (by omega),
          div_eq_of_lt (show t.1 % n-1 < n-1 by omega),add_zero,
          mul_add_mod,o_ (show t.1 % n-1 < n-1 by omega)]
      have:=h_ t.1 n
      rw[add_assoc,show t.1 % n - 1+1=t.1 % n by omega];linarith)
    rw[← A4];exact Q4 k
 exact ⟨hcE,KJ,hdL,K7,Jz,yk,yL⟩
private def qS (n : ℕ) : Matrix (qD n) (qD n) ℝ := fun i j => qF i.1.1 (qK n j).1.1
private noncomputable def qC {n : ℕ} (hn : 3 ≤ n) : Matrix (xo n) (xo n) ℝ :=
 fun p q => -((qS n)⁻¹ ((qK n).symm (qT hn p)) (qJ hn q))
private lemma vU {n : ℕ} (hn : 3 ≤ n) (hA : IsUnit (qS n).det)
 (I J : xt n) (Dw : I.Nonempty) (y6 : I.card = J.card)
 (Vr : ↥I ≃ ↥J) :
 ((u_ fun M : D_ n => q5 hn M = I ∧ xB hn M = J).card : ℝ) ≤
  |(qS n).det| *
   |((qC hn).submatrix (fun i : ↥I => i.1) (fun j : ↥I => (Vr j).1)).det| := by
 let YS:=u_ fun M : D_ n=>q5 hn M=I∧xB hn M=J;by_cases CS : YS.Nonempty
 · refine H_ ?_
   obtain ⟨Vd,hM₀⟩:=CS;obtain ⟨hM₀B,hM₀W⟩:=(m_ hM₀).2;let BI : Finset (q2 n):=I.image (xM hn)
   let WJ : Finset (zN n):=J.image (xT hn)
   have hM₀_off : ∀ b : q2 n,b ∉ BI → ∃ w : zN n,w ∉ WJ∧qH Vd b.1=w.1:=by
     intro b hb;set w:=qH Vd b.1;have ZV : qQ w.1=false:=by
       by_contra Uz;simp only[Bool.not_eq_false] at Uz
       obtain ⟨k,Ug,AA⟩:=(jE hn b.1.1 w.1 b.2 Uz).mp
         (zB Vd b.1).1
       have Ua : k.1 % 2=0:=by
         have:=(xK hn k).1;rw[← Ug,b.1.2] at this;omega
       let p : xo n:=⟨k.1/2,by omega⟩
       have yQ : k=⟨2*p.1,by omega⟩:=f_ (by dsimp[p];omega)
       have Bf : p ∈ I:=hM₀B▸n_ ⟨w_ _,by
         dsimp[xI];rw[← yQ,← Ug,← AA];exact (zB Vd b.1).2⟩
       exact hb (mem_image.mpr ⟨p,Bf, s_ (s_ (by dsimp[xM];rw[← yQ,Ug]))⟩)
     refine ⟨⟨w,ZV⟩,fun Gm=>?_,rfl⟩
     rcases i_ Gm with ⟨q,DN,Fu⟩;have DX : xI hn ⟨2*q.1+1,by omega⟩ ∈ Vd.1 :=
       (m_ (show q ∈ xB hn Vd by rwa [hM₀W])).2
     let bi : qR n:=(qJ hn q).1
     have Jv : qH Vd bi=w:=(xQ Vd bi w).mpr (by
       have Ea : w.1=q3 hn ⟨2*q.1+1,by omega⟩:=c_ (fun x : zN n=>x.1.1) Fu.symm
       rw[Ea,xg];exact DX)
     have Ks : b.1=bi:=(qH Vd).injective Jv.symm
     have FZ : qQ bi.1=true:=(qJ hn q).2
     rw[← Ks,b.2] at FZ;cases FZ
   have hM₀_off_inv : ∀ w : zN n,w ∉ WJ → ∃ b : q2 n,b ∉ BI∧qH Vd b.1=w.1:=by
     intro w hw;set b:=(qH Vd).symm w.1;have VT : qQ b.1=false:=by
       by_contra UK;simp only[Bool.not_eq_false] at UK;have wp : qI w.1.1 b.1:=zM (by
         have:=(zB Vd b).1;simpa [b] using this)
       obtain ⟨k,AA,Ug⟩:=(jE hn w.1.1 b.1 w.2 UK).mp wp;have GK : k.1 % 2=1:=by
         have:=(xK hn k).1;rw[← AA,w.1.2] at this;omega
       let q : xo n:=⟨k.1/2,by omega⟩
       have yQ : k=⟨2*q.1+1,by omega⟩:=f_ (by dsimp[q];omega)
       have DN : q ∈ J:=hM₀W▸n_ ⟨w_ _,by
         dsimp[xI];rw[← yQ,← AA,← Ug,xg]
         have:=(zB Vd b).2;simpa [b] using this⟩
       exact hw (mem_image.mpr ⟨q,DN, s_ (s_ (by dsimp[xT];rw[← yQ,AA]))⟩)
     refine ⟨⟨b,VT⟩,fun Ee=>?_,by simp[b]⟩
     rcases i_ Ee with ⟨p,Bf,Bx⟩;have Av : xI hn ⟨2*p.1,by omega⟩ ∈ Vd.1 :=
       (m_ (show p ∈ q5 hn Vd by rwa [hM₀B])).2
     have ZE : qH Vd b=(qT hn p).1:=(xQ Vd b _).mpr (by
         have DV : b.1=q3 hn ⟨2*p.1,by omega⟩:=c_ (fun x : q2 n=>x.1.1) Bx.symm
         rw[DV];exact Av)
     simp only[b,qf] at ZE
     have:=(qT hn p).2;rw[← ZE,w.2] at this;cases this
   let Wa : ↥I ≃ ↥BI:=ofBijective
     (fun p=>⟨xM hn p.1,X_ _ p.2⟩)
     ⟨fun _ _ h=>s_ (jZ hn (c_ qy h)),fun b=>by
       rcases i_ b.2 with ⟨p,hp,he⟩;exact ⟨⟨p,hp⟩,s_ he⟩⟩
   let YY : ↥J ≃ ↥WJ:=ofBijective
     (fun q=>⟨xT hn q.1,X_ _ q.2⟩)
     ⟨fun _ _ h=>s_ (kI hn (c_ qy h)),fun w=>by
       rcases i_ w.2 with ⟨q,hq,he⟩;exact ⟨⟨q,hq⟩,s_ he⟩⟩
   let Qn : q2 n ≃ zN n :=
     { toFun:=fun b =>
         if hb : b ∈ BI then (YY (Vr (Wa.symm ⟨b,hb⟩))).1
         else ⟨qH Vd b.1,(E_ (hM₀_off b hb)).2▸(r_ (hM₀_off b hb)).2⟩
       invFun:=fun w =>
         if hw : w ∈ WJ then (Wa (Vr.symm (YY.symm ⟨w,hw⟩))).1
         else ⟨(qH Vd).symm w.1,by
           obtain ⟨b,_,Af⟩:=hM₀_off_inv w hw;have : (qH Vd).symm w.1=b.1 :=
             (qH Vd).injective (by rw[Af,qf])
           rw[this];exact b.2⟩
       left_inv:=fun b=>by
         by_cases hb : b ∈ BI
         · dsimp only;rw[dif_pos hb,dif_pos (YY _).2]
           simp only[Subtype.coe_eta,symm_apply_apply,qf]
         · obtain ⟨w,hw,Af⟩:=hM₀_off b hb
           have h1 : (⟨qH Vd b.1,Af.symm▸w.2⟩ : zN n)=w:=s_ Af
           simp only[hb,↓reduceDIte,h1,hw];apply s_;exact (qH Vd).injective (by rw[qf,Af])
       right_inv:=fun w=>by
         by_cases hw : w ∈ WJ
         · simp[hw]
         · obtain ⟨b,hb,Af⟩:=hM₀_off_inv w hw
           have DV : (qH Vd).symm w.1=b.1:=(qH Vd).injective (by rw[Af,qf])
           have h1 : (⟨(qH Vd).symm w.1,DV.symm▸b.2⟩ : q2 n)=b:=s_ DV
           simp only[hw,↓reduceDIte,h1,hb];exact s_ Af }
   obtain ⟨W3,BB,Ud⟩ : ∃ W3 : q2 n ≃ zN n, (∀ p : ↥I,W3 (Wa p).1=(YY (Vr p)).1) ∧
       (∀ b : q2 n,b ∉ BI → (W3 b).1=qH Vd b.1) :=
     ⟨Qn,fun p=>by dsimp only[Qn,Equiv.coe_fn_mk];rw[dif_pos (Wa p).2,
       Subtype.coe_eta,Wa.symm_apply_apply],
       fun b hb=>by dsimp only[Qn,Equiv.coe_fn_mk];rw[dif_neg hb]⟩
   clear Qn hM₀_off hM₀_off_inv
   let wm : qR n → xC n → Prop:=fun b w =>
     if UK : qQ b.1=true then
       if Uz : qQ w.1=true then True
       else (⟨w,e_ Uz⟩ : zN n) ∈ WJ
     else
       let bb : q2 n:=⟨b,e_ UK⟩
       if Uz : qQ w.1=true then bb ∈ BI
       else bb ∉ BI∧w=(W3 bb).1
   let _ : ∀ b w,Decidable (wm b w):=fun _ _=>J_ _
   have Z5 : YS=u_ (fun M : D_ n => ∀ b : qR n,wm b (qH M b)):=by
     ext M;simp only[YS,xx];refine ⟨fun ⟨CJ,Dd⟩ b=>?_,fun Yw=>?_⟩
     · set w:=qH M b
       have wp:=(zB M b).1;have hm:=(zB M b).2;dsimp only[wm]
       by_cases UK : qQ b.1=true<;>by_cases Uz : qQ w.1=true<;>simp only[UK,Uz,↓reduceDIte]
       · obtain ⟨k,AA,Ug⟩:=(jE hn w.1 b.1
           (e_ Uz) UK).mp (zM wp)
         have GK : k.1 % 2=1:=by
           have:=(xK hn k).1;rw[← AA,w.2] at this;omega
         let q : xo n:=⟨k.1/2,by omega⟩
         have yQ : k=⟨2*q.1+1,by omega⟩:=f_ (by dsimp[q];omega)
         have DN : q ∈ J:=Dd▸n_ ⟨w_ _,by
           dsimp[xI];rw[← yQ,← AA,← Ug,xg];exact hm⟩
         exact mem_image.mpr ⟨q,DN, s_ (s_ (AA.trans (c_ (q3 hn) yQ)).symm)⟩
       · obtain ⟨k,Ug,AA⟩:=(jE hn b.1 w.1
           (e_ UK) Uz).mp wp
         have Ua : k.1 % 2=0:=by
           have:=(xK hn k).1;rw[← Ug,b.2] at this;omega
         let p : xo n:=⟨k.1/2,by omega⟩
         have yQ : k=⟨2*p.1,by omega⟩:=f_ (by dsimp[p];omega)
         have Bf : p ∈ I:=CJ▸n_ ⟨w_ _,by
           dsimp[xI];rw[← yQ,← Ug,← AA];exact hm⟩
         exact mem_image.mpr ⟨p,Bf, s_ (s_ (Ug.trans (c_ (q3 hn) yQ)).symm)⟩
       · set bb : q2 n:=⟨b,e_ UK⟩
         have Qr : bb ∉ BI:=by
           rintro Ee;rcases i_ Ee with ⟨p,Bf,Bx⟩;have Av : xI hn ⟨2*p.1,by omega⟩ ∈ M.1 :=
             (m_ (show p ∈ q5 hn M by rwa [CJ])).2
           have Ea : w=(qT hn p).1:=(xQ M b _).mpr (by
             have : b.1=q3 hn ⟨2*p.1,by omega⟩:=c_ (fun x : q2 n=>x.1.1) Bx.symm
             rw[this];exact Av)
           exact Uz (Ea▸(qT hn p).2)
         have Xs:=(jQ hn Vd).2.2.2.2.2.2 (hM₀B.symm▸Dw) M
           (CJ.trans hM₀B.symm) (Dd.trans hM₀W.symm)
         have yv : bb ∉ univ.image (xM hn) ∨ ∃ p,xM hn p=bb∧p ∉ q5 hn M:=by
           by_cases FQ : bb ∈ univ.image (xM hn)
           · rcases i_ FQ with ⟨p,_,Bx⟩
             exact B_ ⟨p,Bx,fun Dm=>Qr (Bx▸X_ _ (CJ▸Dm))⟩
           · exact A_ FQ
         have VA : w=qH Vd b:=(vT hn).2.2 M Vd (CJ.trans hM₀B.symm) (Dd.trans hM₀W.symm)
             Xs bb yv
         have Z7 : (W3 bb).1=qH Vd b:=Ud bb Qr
         exact ⟨Qr,VA.trans Z7.symm⟩
     · have BJ : q5 hn M=I:=by
         ext p;simp only[q5,xx];let bb:=xM hn p;let wi:=qT hn p
         have yE : xI hn ⟨2*p.1,by omega⟩ ∈ M.1 ↔ qH M bb.1=wi.1:=(xQ M bb.1 wi.1).symm
         rw[yE];refine ⟨fun he=>?_,fun Bf=>?_⟩
         · have ha:=Yw bb.1;rw[he] at ha
           simp only[wm,bb.2,wi.2,qa,↓reduceDIte] at ha;rcases i_ ha with ⟨p',G7,Fi⟩
           exact jZ hn Fi▸G7
         · have hBI : bb ∈ BI:=X_ _ Bf
           have ha:=Yw bb.1;set w:=qH M bb.1;have Uz : qQ w.1=true:=by
             by_contra Bz;simp only[wm,bb.2,Bz,hBI,qa, ↓reduceDIte] at ha;exact ha.1 trivial
           obtain ⟨k,Ug,AA⟩:=(jE hn bb.1.1 w.1 bb.2 Uz).mp
             (zB M bb.1).1
           have Ua : k=⟨2*p.1,by omega⟩:=kH hn Ug.symm
           exact s_ (AA.trans (c_ (q1 hn) Ua))
       have Kk : xB hn M ⊆ J:=by
         intro q hq;have DX : xI hn ⟨2*q.1+1,by omega⟩ ∈ M.1:=(m_ hq).2
         let bi:=qJ hn q;let wb:=xT hn q;have he : qH M bi.1=wb.1 :=
           (xQ M bi.1 wb.1).mpr (by rw[xg];exact DX)
         have ha:=Yw bi.1;rw[he] at ha;simp only[wm,bi.2,wb.2,qa,↓reduceDIte] at ha
         rcases i_ ha with ⟨q',Ad,Fr⟩;exact kI hn Fr▸Ad
       have JP : (xB hn M).card=J.card:=(jQ hn M).1.symm.trans (BJ▸y6)
       exact ⟨BJ,eq_of_subset_of_card_le Kk JP.ge⟩
   let _ : DecidableEq (qD n ⊕ q2 n):=instDecidableEqSum
   let eB : qD n ⊕ q2 n ≃ qR n:=j8 n
   let eW : qD n ⊕ q2 n ≃ xC n:=(sumCongr (qK n) W3).trans (j9 n)
   have XR : (YS.card:ℝ) = |(of fun x y : qD n ⊕ q2 n =>
       if wm (eB x) (eW y) then qF (eB x).1 (eW y).1 else 0).det|:=by
     rw[Z5];exact ki (by omega) eB eW wm
   rw[XR];set A:=qS n;let We : Matrix (qD n) (q2 n) ℝ:=fun i j =>
     if wm i.1 (W3 j).1 then qF i.1.1 (W3 j).1.1 else 0
   let Wc : Matrix (q2 n) (qD n) ℝ:=fun i j =>
     if wm i.1 (qK n j).1 then qF i.1.1 (qK n j).1.1 else 0
   let Wb : Matrix (q2 n) (q2 n) ℝ:=fun i j =>
     if wm i.1 (W3 j).1 then qF i.1.1 (W3 j).1.1 else 0
   have V1 : (of fun x y : qD n ⊕ q2 n =>
       if wm (eB x) (eW y) then qF (eB x).1 (eW y).1 else 0) =
       fromBlocks A We Wc Wb:=by
     ext (i | i) (j | j)
     · change (if wm i.1 (qK n j).1 then _ else 0)=_
       exact if_pos (by dsimp only[wm];rw[dif_pos i.2,dif_pos (qK n j).2];trivial)
     · rfl
     · rfl
     · rfl
   let _ : Invertible A:=Matrix.invertibleOfIsUnitDet A hA
   rw[V1,Matrix.det_fromBlocks₁₁,abs_mul];refine c_ (|A.det| * ·) ?_
   set S:=Wb - Wc*A⁻¹ * We;have Xj : ∀ (a : q2 n) (c : kX n),wm a.1 c.1 ↔ a ∈ BI:=fun a c=>by
     simp only[wm,a.2,c.2,qa,↓reduceDIte]
   have Qh : ∀ (a : q2 n) (c : zN n), wm a.1 c.1 ↔ a ∉ BI∧c.1=(W3 a).1:=fun a c=>by
     simp only[wm,a.2,c.2,qa,↓reduceDIte]
   have Jx : ∀ (a : qD n) (c : zN n),wm a.1 c.1 ↔ c ∈ WJ:=fun a c=>by
     simp only[wm,a.2,c.2,qa,↓reduceDIte]
   have XK : ∀ i : q2 n,i ∉ BI → ∀ j : qD n,Wc i j=0:=fun i hi j =>
     if_neg (mt (Xj i (qK n j)).mp hi)
   have Xw : ∀ i j : q2 n,i ∉ BI → i≠j → Wb i j=0:=fun i j _ Yy =>
     if_neg fun g=>Yy (W3.injective (s_ ((Qh i (W3 j)).mp g).2)).symm
   have Zn : ∀ i : q2 n,i ∉ BI → |Wb i i| = 1:=fun i hi=>by
     dsimp only[Wb];rw[if_pos ((Qh i (W3 i)).mpr ⟨hi,rfl⟩),Ud i hi]
     rcases z9 (zB Vd i.1).1 with h|h<;>(rw[h];norm_num)
   have K8 : ∀ i : q2 n,i ∈ BI → ∀ j : q2 n,Wb i j=0:=fun i hi j =>
     if_neg fun g=>((Qh i (W3 j)).mp g).1 hi
   have ZY : ∀ p q : ↥I, -(Wc*A⁻¹ * We) (Wa p).1 (Wa q).1=(qC hn) p.1 (Vr q).1:=by
     intro p q;have ZC : ∀ (k : xn n) (x : qB n),qQ x=true →
         qF (q3 hn k) x=if x=q1 hn k then 1 else 0:=fun k x hx=>by
       split_ifs with he
       · exact he▸(xK hn k).2.2.2.2
       · by_contra Ys
         obtain ⟨k',hk,DG⟩:=(jE hn _ x (xK hn k).2.1 hx).mp
           ((jP _ _).mp Ys)
         exact he (DG.trans (c_ (q1 hn) (kH hn hk.symm)))
     have JW : ∀ j,Wc (Wa p).1 j =
         if j=(qK n).symm (qT hn p.1) then 1 else 0:=fun j=>by
       dsimp only[Wc];rw[if_pos ((Xj (Wa p).1 (qK n j)).mpr (Wa p).2)]
       refine (ZC ⟨2*p.1.1,by omega⟩ _ (qK n j).2).trans (if_congr ⟨fun h =>
         (qK n).injective (by rw[qf];exact s_ (s_ h)), fun h=>by rw[h,qf];rfl⟩ rfl rfl)
     have Jo : ∀ i,We i (Wa q).1=if i=qJ hn (Vr q).1 then 1 else 0:=fun i=>by
       have Z7:=BB q;dsimp only[We];rw[if_pos ((Jx i _).mpr (by rw[Z7];exact (YY (Vr q)).2)),Z7,jX]
       exact (ZC ⟨2*(Vr q).1.1+1,by omega⟩ _ i.2).trans
         (if_congr ⟨fun h=>s_ (s_ h),fun h=>c_ (·.1.1) h⟩ rfl rfl)
     simp only[mul_apply,JW,Jo,ite_mul,one_mul,zero_mul,
       mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
     rfl
   let J0 : ↥I ⊕ {b : q2 n // b ∉ BI} ≃ q2 n :=
     { toFun:=fun | inl p=>(Wa p).1 | inr b=>b.1
       invFun:=fun b=>if hb : b ∈ BI then inl (Wa.symm ⟨b,hb⟩) else inr ⟨b,hb⟩
       left_inv:=fun x=>by
         rcases x with p|⟨b,hb⟩
         · dsimp only;rw[dif_pos (Wa p).2,Wa.symm_apply_apply]
         · dsimp only;rw[dif_neg hb]
       right_inv:=fun b=>by
         dsimp only;by_cases hb : b ∈ BI
         · rw[dif_pos hb];exact c_ qy (Wa.apply_symm_apply ⟨b,hb⟩)
         · rw[dif_neg hb] }
   let _ : DecidableEq (↥I ⊕ {b : q2 n // b ∉ BI}):=Classical.decEq _
   let _ : Fintype {b : q2 n // b ∉ BI}:=@Subtype.fintype _ _ (fun _=>J_ _) inferInstance
   rw[Matrix.invOf_eq_nonsing_inv,show Wb - Wc*A⁻¹ * We=S from rfl];let Y4 : Matrix ↥I ↥I ℝ :=
     (qC hn).submatrix (fun i : ↥I=>i.1) (fun j : ↥I=>(Vr j).1)
   let Yd : Matrix ↥I {b : q2 n // b ∉ BI} ℝ:=fun p b=>S (Wa p).1 b.1
   let _ : DecidableEq {b : q2 n // b ∉ BI}:=Classical.decEq _
   let YP : Matrix {b : q2 n // b ∉ BI} {b : q2 n // b ∉ BI} ℝ:=diagonal fun b=>Wb b.1 b.1
   have Kd : reindex J0.symm J0.symm S=fromBlocks Y4 Yd 0 YP:=by
     ext (p | b) (q | c)
     · change Wb (Wa p).1 (Wa q).1 - (Wc*A⁻¹ * We) (Wa p).1 (Wa q).1=_
       rw[K8 _ (Wa p).2,zero_sub];exact ZY p q
     · rfl
     · change Wb b.1 (Wa q).1 - (Wc*A⁻¹ * We) b.1 (Wa q).1=0
       have Ys : b.1≠(Wa q).1:=fun h=>b.2 (h▸(Wa q).2)
       have Ei : (Wc*A⁻¹ * We) b.1 (Wa q).1=0:=by
         rw[qx];simp only[mul_apply,XK b.1 b.2,zero_mul,sum_const_zero]
       rw[Xw b.1 (Wa q).1 b.2 Ys,Ei,sub_zero]
     · change Wb b.1 c.1 - (Wc*A⁻¹ * We) b.1 c.1=YP b c
       have Ei : (Wc*A⁻¹ * We) b.1 c.1=0:=by
         rw[qx];simp only[mul_apply,XK b.1 b.2,zero_mul,sum_const_zero]
       rw[Ei,sub_zero];dsimp only[YP,diagonal_apply];by_cases Ub : b=c
       · rw[if_pos Ub,Ub]
       · rw[if_neg Ub];exact Xw b.1 c.1 b.2 fun h=>Ub (s_ h)
   rw[show S.det=Y4.det*YP.det by
         rw[← det_reindex_self J0.symm S,Kd]
         convert Matrix.det_fromBlocks_zero₂₁ Y4 Yd YP,
       abs_mul];dsimp only[YP]
   rw[det_diagonal,abs_prod];have h1 : (∏ b : {b : q2 n // b ∉ BI},|Wb b.1 b.1|)=1 :=
     prod_eq_one fun b _=>Zn b.1 b.2
   rw[h1,mul_one]
 · change ((YS.card:ℕ):ℝ) ≤ _
   rw[not_nonempty_iff_eq_empty.mp CS,card_empty,cast_zero];exact l_ (N_ _) (N_ _)
private def vV {n : ℕ} (p : xo n) : Bool :=
 let Ws:=(2 * p.1) % (n - 1)
 (1152 ≤ Ws) && (Ws + 1152 ≤ n - 1)
private def xW (n : ℕ) : xt n := u_ fun p => vV p = true
private lemma jR {n : ℕ} (p : xo n) : p ∈ xW n ↔
 1152 ≤ (2 * p.1) % (n - 1) ∧ (2 * p.1) % (n - 1) + 1152 ≤ n - 1 := by
 simp[xW,vV,Bool.and_eq_true]
private lemma zT {n : ℕ} (hn : 2400 ≤ n) : (xW n).card ≤ 2 * n - 8 ∧
 2 * (n - 1) - (xW n).card ≤ 4616 ∧ (∀ p ∈ xW n, 0 < p.1 ∧ p.1 + 1 < 2 * (n - 1)) := by
 have ws : ∀ p ∈ xW n,0 < p.1∧p.1+1<2*(n-1):=by
  intro p hp;obtain ⟨h1,h2⟩:=(jR p).mp hp
  refine ⟨by by_contra h0;simp[show p.1=0 by omega] at h1,?_⟩;by_contra hl
  have zc : 2*p.1=3*(n-1)+(n-3):=by omega
  rw[zc,show 3*(n-1)+(n-3)=(n-3)+(n-1)*3 by ring,Nat.add_mul_mod_self_left,
    o_ (by omega)] at h2
  omega
 have U5 : (xW n).card≤2*n - 8:=by
  let Y0 : xt n :=
   {⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩, ⟨4,by omega⟩,⟨5,by omega⟩}
  have wr : xW n ⊆ univ \ Y0:=fun p hp=>by
   refine mem_sdiff.mpr ⟨w_ p,fun hb=>?_⟩
   have h1:=((jR p).mp hp).1;simp only[Y0,mem_insert,qp,ext_iff] at hb
   rcases hb with h|h|h|h|h|h <;>
    (rw[h,o_ (by omega)] at h1;omega)
  have Ub : Y0.card=6:=by
   dsimp only[Y0];simp[ext_iff]
  have:=card_le_card wr
  rw[Finset.card_sdiff,Finset.inter_eq_left.mpr (subset_univ _),card_univ, qo,Ub] at this;omega
 have Jw : 2*(n-1) - (xW n).card≤4616:=by
  have Yu : 2*(n-1) - (xW n).card=(u_ fun p : xo n=>p ∉ xW n).card:=by
   have:=xl (s:=univ) (p:=(· ∈ xW n))
   simp only[filter_mem_eq_inter,univ_inter,card_univ, qo] at this
   exact (Nat.eq_sub_of_add_eq ((Nat.add_comm _ _).trans this)).symm
  rw[Yu];let f : Fin 4 × Fin 1154 → xo n:=fun ⟨s,j⟩ =>
   if j.1<577 then ⟨(s.1*(n-1)+2*j.1)/2,
    by have : s.1*(n-1)≤3*(n-1):=M_ _ (by omega);omega⟩
   else ⟨(s.1*(n-1)+(n-1-1153)+2*(j.1-577))/2,by
    have : s.1*(n-1)≤3*(n-1):=M_ _ (by omega)
    have:=j.2;omega⟩
  have wr : (u_ fun p : xo n=>p ∉ xW n) ⊆ univ.image f:=by
   intro p hp;have yf:=(m_ hp).2;rw[jR] at yf
   let s : Fin 4:=⟨(2*p.1)/(n-1),q_ (by have:=p.2;omega)⟩
   set Ws:=(2*p.1) % (n-1);have AU : s.1*(n-1)+Ws=2*p.1:=by
    dsimp[s,Ws];have:=h_ (2*p.1) (n-1);nlinarith
   have AJ : Ws < n - 1:=k_ _ (by omega)
   have Qs : Ws<1152∨n-1-1152 < Ws:=by omega
   set S:=s.1*(n-1);have hSp : S+Ws=2*p.1:=AU
   rcases Qs with Uc|F4
   · let j : Fin 1154:=⟨(Ws+1)/2,by omega⟩
     refine mem_image.mpr ⟨(s,j),w_ _,Fin.ext ?_⟩
     dsimp only[f,j];rw[if_pos (by omega)];dsimp only;change (S+_)/2=p.1;omega
   · let j : Fin 1154:=⟨577+(Ws - (n-1-1153)+1)/2,by omega⟩
     refine mem_image.mpr ⟨(s,j),w_ _,Fin.ext ?_⟩
     dsimp only[f,j];rw[if_neg (by omega)];dsimp only;change (S+_+_)/2=p.1;omega
  refine (card_le_card wr).trans (Finset.card_image_le.trans ?_)
  simp
 exact ⟨U5,Jw,ws⟩
private lemma vW {n : ℕ} (Yq : 1 ≤ n) (WY : Bool) (c : qB n) :
 (c.1.2.1.1 = 0 ∧ 1 ≤ c.1.1.1 ∧ c.1.1.1 + 1 ≤ n ∧ c.1.2.2.1 = 1 →
  (qL Yq WY c).1.1.1 = c.1.1.1 ∧ (qL Yq WY c).1.2.1.1 = 0 ∧ (qL Yq WY c).1.2.2.1 =
   if ((c.1.1.1 % 2 == 0) == WY) then 2 else 0) ∧
 (c.1.1.1 = n ∧ 1 ≤ c.1.2.1.1 ∧ c.1.2.1.1 + 1 ≤ n ∧ c.1.2.2.1 = 2 →
  (qL Yq WY c).1.1.1 = n ∧ (qL Yq WY c).1.2.1.1 = c.1.2.1.1 ∧ (qL Yq WY c).1.2.2.1 =
   if (((n + c.1.2.1.1) % 2 == 0) == WY) then 1 else 3) ∧
 (c.1.2.1.1 = n ∧ 1 ≤ c.1.1.1 ∧ c.1.1.1 + 1 ≤ n ∧ c.1.2.2.1 = 3 →
  (qL Yq WY c).1.1.1 = c.1.1.1 ∧ (qL Yq WY c).1.2.1.1 = n ∧ (qL Yq WY c).1.2.2.1 =
   if (((n + c.1.1.1) % 2 == 0) == WY) then 0 else 2) ∧
 (c.1.1.1 = 0 ∧ 1 ≤ c.1.2.1.1 ∧ c.1.2.1.1 + 1 ≤ n ∧ c.1.2.2.1 = 0 →
  (qL Yq WY c).1.1.1 = 0 ∧ (qL Yq WY c).1.2.1.1 = c.1.2.1.1 ∧ (qL Yq WY c).1.2.2.1 =
   if ((c.1.2.1.1 % 2 == 0) == WY) then 3 else 1) := by
 have Qw : ∀ k:ℕ,((k+1) % 2 == 0) = !(k % 2 == 0):=fun k=>by
  cases h : k % 2 == 0 <;>
   simp only[beq_iff_eq,beq_eq_false_iff_ne,ne_eq,Bool.not_true,Bool.not_false] at h ⊢<;>omega
 refine ⟨fun ⟨g1,g2,g3,g4⟩ => ?_,fun ⟨g1,g2,g3,g4⟩ => ?_,
  fun ⟨g1,g2,g3,g4⟩ => ?_,fun ⟨g1,g2,g3,g4⟩ => ?_⟩
 · change (km n WY _ _ _).1=_∧(km n WY _ _ _).2.1=_∧(km n WY _ _ _).2.2=_;unfold km
   rw[if_neg (by omega),if_pos g1,if_neg (by omega),if_neg (by omega),
       if_neg (by omega),if_neg (by omega)];exact ⟨rfl,rfl,rfl⟩
 · change (km n WY _ _ _).1=_∧(km n WY _ _ _).2.1=_∧(km n WY _ _ _).2.2=_;unfold km
   rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos g1,
       if_neg (by omega),if_neg (by omega)]
   refine ⟨rfl,rfl,?_⟩;dsimp only
   simp only[show n+1+c.1.2.1.1=(n+c.1.2.1.1)+1 by omega,Qw]
   cases ((n+c.1.2.1.1) % 2 == 0)<;>cases WY<;>rfl
 · change (km n WY _ _ _).1=_∧(km n WY _ _ _).2.1=_∧(km n WY _ _ _).2.2=_;unfold km
   rw[if_neg (by omega),if_neg (by omega),if_pos g1,if_neg (by omega),
       if_neg (by omega),if_neg (by omega),if_neg (by omega)]
   refine ⟨rfl,rfl,?_⟩;dsimp only;simp only[show n+1+c.1.1.1=(n+c.1.1.1)+1 by omega,Qw]
   cases ((n+c.1.1.1) % 2 == 0)<;>cases WY<;>rfl
 · change (km n WY _ _ _).1=_∧(km n WY _ _ _).2.1=_∧(km n WY _ _ _).2.2=_;unfold km
   rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
       if_neg (by omega),if_neg (by omega)];exact ⟨rfl,rfl,rfl⟩
private lemma vX {n r0 r1 : ℕ} (bl : Bool) (h1 : 1152 ≤ r0) (h2 : r0 + 1152 ≤ n - 1)
 (he : (bl = true → r1 = r0 + 1) ∧ (bl = false → r1 = r0 - 1)) :
 (r1 + 1 = if bl then r0 + 2 else r0) ∧ (n - 1 - r1 = if bl then n - 2 - r0 else n - r0) ∧
 (r0 % 2 = 0 → (r1 + 1) % 2 = 0) ∧ ((n + r0) % 2 = 1 → (n + (r1 + 1)) % 2 = 1) ∧
 ((n + (n - 1 - r0)) % 2 = 1 → (n + (n - 1 - r1)) % 2 = 0) ∧
 ((n - 1 - r0) % 2 = 0 → (n - 1 - r1) % 2 = 1) := by
 cases bl
 · have:=he.2 rfl;simp only[qa,↓reduceIte];omega
 · have:=he.1 rfl;simp only[↓reduceIte];omega
private lemma vY {n s : ℕ} {b w x y : qB n}
 (dB dW dX dY : ℕ) (hb : b.1.2.2.1 = dB) (hw : w.1.2.2.1 = dW)
 (hx : x.1.2.2.1 = dX) (hy : y.1.2.2.1 = dY)
 (Yz : b.1.1.1 = x.1.1.1 ∧ b.1.2.1.1 = x.1.2.1.1)
 (FS : y.1.1.1 = w.1.1.1 ∧ y.1.2.1.1 = w.1.2.1.1)
 (ha : (y.1.2.1.1 = x.1.2.1.1 ∧ ((dY = 0 ∧ dX = 2 ∧ x.1.1.1 = y.1.1.1 + 1) ∨
  (dX = 0 ∧ dY = 2 ∧ y.1.1.1 = x.1.1.1 + 1))) ∨
  (y.1.1.1 = x.1.1.1 ∧ ((dY = 1 ∧ dX = 3 ∧ x.1.2.1.1 = y.1.2.1.1 + 1) ∨
   (dX = 1 ∧ dY = 3 ∧ y.1.2.1.1 = x.1.2.1.1 + 1))))
 (hc : (s = 0 ∧ dB = 1 ∧ dW = 1 ∧ ((dX = 0 ∧ dY = 2) ∨ (dX = 2 ∧ dY = 0))) ∨
  (s = 1 ∧ dB = 2 ∧ dW = 2 ∧ ((dX = 1 ∧ dY = 3) ∨ (dX = 3 ∧ dY = 1))) ∨
  (s = 2 ∧ dB = 3 ∧ dW = 3 ∧ ((dX = 2 ∧ dY = 0) ∨ (dX = 0 ∧ dY = 2))) ∨
  (s = 3 ∧ dB = 0 ∧ dW = 0 ∧ ((dX = 3 ∧ dY = 1) ∨ (dX = 1 ∧ dY = 3)))) :
 qI y x ∧ -(qF y x * qF b x * qF y w) = if s < 2 then -1 else 1 := by
 have Y8 : ∀ {u v : qB n},u.1.1.1=v.1.1.1 → u.1.2.1.1=v.1.2.1.1 →
  ((u.1.2.2.1+1) % 4=v.1.2.2.1∨(v.1.2.2.1+1) % 4=u.1.2.2.1) →
  qF u v=if (u.1.2.2.1=0∧v.1.2.2.1=3)∨(u.1.2.2.1=3∧v.1.2.2.1=0)
   then -1 else 1:=fun {u v} e1 e2 e3=>by
  dsimp only[qF];by_cases g : (u.1.2.2.1=0∧v.1.2.2.1=3)∨(u.1.2.2.1=3∧v.1.2.2.1=0)
  · rw[if_pos ⟨f_ e1,f_ e2,g⟩,if_pos g]
  · rw[if_neg fun h=>g h.2.2,if_pos (A_ ⟨f_ e1,f_ e2,e3⟩),if_neg g]
 have B9 : qI y x:=by
  dsimp only[qI];simp only[ext_iff,hx,hy];exact B_ ha
 have Ym : qF y x=1:=by
  dsimp only[qF];rw[if_neg fun g=>by
   have:=xw g.1;have:=xw g.2.1;omega,if_pos B9]
 refine ⟨B9,?_⟩
 rw[Ym,Y8 Yz.1 Yz.2 (by omega),Y8 FS.1 FS.2 (by omega),hb,hx,hy,hw]
 rcases hc with ⟨rfl,rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ |
  ⟨rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
  ⟨rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
  ⟨rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩<;>norm_num
private lemma vZ {n : ℕ} (Yq : 1 ≤ n) (WY : Bool) (s rp rq : ℕ)
 (Un : s < 4) (Bu : 1152 ≤ rp) (A7 : rp + 1152 ≤ n - 1)
 (y5 : 1 ≤ rp + 1 ∧ rp + 2 ≤ n ∧ 1 ≤ n - 1 - rp ∧ n - rp ≤ n)
 (y4 : 1 ≤ rq + 1 ∧ rq + 2 ≤ n ∧ 1 ≤ n - 1 - rq ∧ n - rq ≤ n)
 (erq : (WY = true → rq = rp + 1) ∧ (WY = false → rq = rp - 1))
 (y7 : (s = 0 → rp % 2 = 0) ∧ (s = 1 → (n + rp) % 2 = 1) ∧
  (s = 2 → (n + (n - 1 - rp)) % 2 = 1) ∧ (s = 3 → (n - 1 - rp) % 2 = 0))
 (b0 w0 : qB n)
 (Ub : (s = 0 → b0.1.1.1 = rp + 1 ∧ b0.1.2.1.1 = 0 ∧ b0.1.2.2.1 = 1) ∧
  (s = 1 → b0.1.1.1 = n ∧ b0.1.2.1.1 = rp + 1 ∧ b0.1.2.2.1 = 2) ∧
  (s = 2 → b0.1.1.1 = n - 1 - rp ∧ b0.1.2.1.1 = n ∧ b0.1.2.2.1 = 3) ∧
  (s = 3 → b0.1.1.1 = 0 ∧ b0.1.2.1.1 = n - 1 - rp ∧ b0.1.2.2.1 = 0))
 (A8 : (s = 0 → w0.1.1.1 = rq + 1 ∧ w0.1.2.1.1 = 0 ∧ w0.1.2.2.1 = 1) ∧
  (s = 1 → w0.1.1.1 = n ∧ w0.1.2.1.1 = rq + 1 ∧ w0.1.2.2.1 = 2) ∧
  (s = 2 → w0.1.1.1 = n - 1 - rq ∧ w0.1.2.1.1 = n ∧ w0.1.2.2.1 = 3) ∧
  (s = 3 → w0.1.1.1 = 0 ∧ w0.1.2.1.1 = n - 1 - rq ∧ w0.1.2.2.1 = 0)) :
 qI (qL Yq WY w0) (qL Yq WY b0) ∧ -(qF (qL Yq WY w0) (qL Yq WY b0) *
  qF b0 (qL Yq WY b0) * qF (qL Yq WY w0) w0) =
  if s < 2 then -1 else 1 := by
 have UK : ∀ m a c:ℕ,(if ((m % 2 == 0) == WY)=true then a else c) =
  if WY=true then (if m % 2=0 then a else c) else if m % 2=0 then c else a :=
  fun m a c=>by
   by_cases g : m % 2=0
   · have e : (m % 2 == 0)=true:=beq_iff_eq.mpr g
     cases WY<;>rw[e]
     · rw[if_neg nofun,if_neg nofun,if_pos g]
     · have ht : (true == true)=true:=rfl;rw[if_pos ht,if_pos rfl,if_pos g]
   · have e : (m % 2 == 0)=false:=beq_eq_false_iff_ne.mpr g
     cases WY<;>rw[e]
     · have hf : (false == false)=true:=rfl;rw[if_pos hf,if_neg nofun,if_neg g]
     · rw[if_neg nofun,if_pos rfl,if_neg g]
 have fB:=vW Yq WY b0;have fW:=vW Yq WY w0
 generalize qL Yq WY b0 = xb0 at fB ⊢
 generalize qL Yq WY w0 = yw0 at fW ⊢
 have UB : ∀ {a c m : ℕ},m % 2=0 →
  (if WY=true then (if m % 2=0 then a else c) else if m % 2=0 then c else a) =
   if WY then a else c:=fun hm=>by rw[if_pos hm,if_pos hm]
 have Zk : ∀ {a c m : ℕ},m % 2=1 →
  (if WY=true then (if m % 2=0 then a else c) else if m % 2=0 then c else a) =
   if WY then c else a:=fun {_ _ m} hm=>by
  cases WY<;>simp only[↓reduceIte,qa,show ¬m % 2=0 by omega]
 obtain ⟨Cr,FD,p0,p1,p2,p3⟩:=vX WY Bu A7 erq;clear erq
 rcases (zb s (by omega)) with hs|hs|hs|hs
 · rcases Ub.1 hs with ⟨b1,b2,b3⟩;rcases A8.1 hs with ⟨w1,w2,w3⟩;have UC:=y7.1 hs
   obtain ⟨x1,x2,x3⟩:=fB.1 ⟨b2,b1▸y5.1,b1▸y5.2.1,b3⟩
   obtain ⟨y1,y2,y3⟩:=fW.1 ⟨w2,w1▸y4.1,w1▸y4.2.1,w3⟩;clear fB fW Ub A8 y7
   simp only[UK] at x3 y3;rw[b1] at x1 x3;rw[w1] at y1 y3
   refine vY 1 1 (if WY then 0 else 2) (if WY then 2 else 0) b3 w3
     (x3.trans (Zk (by omega))) (y3.trans (UB (p0 UC))) ⟨b1.trans x1.symm,b2.trans x2.symm⟩
     ⟨y1.trans w1.symm,y2.trans w2.symm⟩ ?_
     (A_ ⟨hs,rfl,rfl,by cases WY<;>[exact B_ ⟨rfl,rfl⟩;exact A_ ⟨rfl,rfl⟩]⟩)
   rw[x1,x2,y1.trans Cr,y2];clear * -
   cases WY<;>[exact A_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩;
     exact A_ ⟨rfl,B_ ⟨rfl,rfl,rfl⟩⟩]
 · rcases Ub.2.1 hs with ⟨b1,b2,b3⟩;rcases A8.2.1 hs with ⟨w1,w2,w3⟩
   have UC:=y7.2.1 hs;obtain ⟨x1,x2,x3⟩:=fB.2.1 ⟨b1,b2▸y5.1,b2▸y5.2.1,b3⟩
   obtain ⟨y1,y2,y3⟩:=fW.2.1 ⟨w1,w2▸y4.1,w2▸y4.2.1,w3⟩;clear fB fW Ub A8 y7
   simp only[UK] at x3 y3;rw[b2] at x2 x3;rw[w2] at y2 y3
   refine vY 2 2 (if WY then 1 else 3) (if WY then 3 else 1) b3 w3
     (x3.trans (UB (by omega))) (y3.trans (Zk (p1 UC))) ⟨b1.trans x1.symm,b2.trans x2.symm⟩
     ⟨y1.trans w1.symm,y2.trans w2.symm⟩ ?_
     (B_ (A_ ⟨hs,rfl,rfl,
       by cases WY<;>[exact B_ ⟨rfl,rfl⟩;exact A_ ⟨rfl,rfl⟩]⟩))
   rw[x1,x2,y1,y2.trans Cr];clear * -
   cases WY<;>[exact B_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩;
     exact B_ ⟨rfl,B_ ⟨rfl,rfl,rfl⟩⟩]
 · rcases Ub.2.2.1 hs with ⟨b1,b2,b3⟩;rcases A8.2.2.1 hs with ⟨w1,w2,w3⟩
   have UC:=y7.2.2.1 hs;obtain ⟨x1,x2,x3⟩:=fB.2.2.1 ⟨b2,b1▸y5.2.2.1,by clear * - b1 y5;omega,b3⟩
   obtain ⟨y1,y2,y3⟩:=fW.2.2.1 ⟨w2,w1▸y4.2.2.1,by clear * - w1 y4;omega,w3⟩
   clear fB fW Ub A8 y7;simp only[UK] at x3 y3;rw[b1] at x1 x3;rw[w1] at y1 y3
   refine vY 3 3 (if WY then 2 else 0) (if WY then 0 else 2) b3 w3
     (x3.trans (Zk UC)) (y3.trans (UB (p2 UC))) ⟨b1.trans x1.symm,b2.trans x2.symm⟩
     ⟨y1.trans w1.symm,y2.trans w2.symm⟩ ?_
     (B_ (B_ (A_ ⟨hs,rfl,rfl,
       by cases WY<;>[exact B_ ⟨rfl,rfl⟩;exact A_ ⟨rfl,rfl⟩]⟩)))
   rw[x1,x2,y1.trans FD,y2];clear * - A7
   cases WY<;>[exact A_ ⟨rfl,B_ ⟨rfl,rfl,by rw[if_neg nofun];omega⟩⟩;
     exact A_ ⟨rfl,A_ ⟨rfl,rfl,by rw[if_pos rfl];omega⟩⟩]
 · rcases Ub.2.2.2 hs with ⟨b1,b2,b3⟩;rcases A8.2.2.2 hs with ⟨w1,w2,w3⟩
   have UC:=y7.2.2.2 hs;obtain ⟨x1,x2,x3⟩:=fB.2.2.2 ⟨b1,b2▸y5.2.2.1,by clear * - b2 y5;omega,b3⟩
   obtain ⟨y1,y2,y3⟩:=fW.2.2.2 ⟨w1,w2▸y4.2.2.1,by clear * - w2 y4;omega,w3⟩
   clear fB fW Ub A8 y7;simp only[UK] at x3 y3;rw[b2] at x2 x3;rw[w2] at y2 y3
   refine vY 0 0 (if WY then 3 else 1) (if WY then 1 else 3) b3 w3
     (x3.trans (UB UC)) (y3.trans (Zk (p3 UC))) ⟨b1.trans x1.symm,b2.trans x2.symm⟩
     ⟨y1.trans w1.symm,y2.trans w2.symm⟩ ?_
     (B_ (B_ (B_ ⟨hs,rfl,rfl,
       by cases WY<;>[exact B_ ⟨rfl,rfl⟩;exact A_ ⟨rfl,rfl⟩]⟩)))
   rw[x1,x2,y1,y2.trans FD];clear * - A7
   cases WY<;>[exact B_ ⟨rfl,B_ ⟨rfl,rfl,by rw[if_neg nofun];omega⟩⟩;
     exact B_ ⟨rfl,A_ ⟨rfl,rfl,by rw[if_pos rfl];omega⟩⟩]
private lemma v5 {n : ℕ} (hn : 2400 ≤ n) (WY : Bool) (i : ↥(xW n)) :
 let Yq : 1 ≤ n := by omega
 let Yp : 3 ≤ n:=by omega
 let q : xo n :=
  if WY then i.1
  else ⟨i.1.1-1,by have:=(zT hn).2.2 i.1 i.2;omega⟩
 let b:=(xM Yp i.1).1.1;let w:=(xT Yp q).1.1;let x:=qL Yq WY b;let y:=qL Yq WY w
 qI y x ∧ -(qF y x*qF b x*qF y w)=(if (2*i.1.1)/(n-1)<2 then -1 else 1):=by
 intro Yq Yp q b w x y;have QI:=(zT hn).2.2;obtain ⟨AE,AT⟩:=(jR i.1).mp i.2
 have UN : (2*i.1.1)/(n-1)<4:=q_ (by have:=i.1.2;linarith)
 set s:=(2*i.1.1)/(n-1);set rp:=(2*i.1.1) % (n-1)
 have Bu : 1152 ≤ rp:=AE;have A7 : rp+1152 ≤ n - 1:=AT
 have AP : s*(n-1)+rp=2*i.1.1:=by
  rw[mul_comm];exact h_ (2*i.1.1) (n-1)
 have ym : s*(n-1)=2*i.1.1 - rp:=by omega
 have Xy : (2*q.1+1)/(n-1)=s ∧
  (2*q.1+1) % (n-1)=(if WY then rp+1 else rp-1):=by
  cases WY<;>simp only[q,↓reduceIte,qa]
  · have h0:=QI i.1 i.2
    have he : 2*(i.1.1-1)+1=(rp-1)+s*(n-1):=by rw[ym];omega
    exact ⟨by rw[he,xa _ _ (by omega), div_eq_zero_iff.mpr (B_ (by omega)),zero_add],
      by rw[he,qz,o_ (by omega)]⟩
  · have he : 2*i.1.1+1=(rp+1)+s*(n-1):=by rw[ym];omega
    exact ⟨by rw[he,xa _ _ (by omega), div_eq_zero_iff.mpr (B_ (by omega)),zero_add],
      by rw[he,qz,o_ (by omega)]⟩
 have CB : ∀ (k : xn n) (r0:ℕ),r0 < n-1 → k.1=s*(n-1)+r0 →
  (s=0 → (q3 Yp k).1.1.1=r0+1∧(q3 Yp k).1.2.1.1=0∧(q3 Yp k).1.2.2.1=1) ∧
  (s=1 → (q3 Yp k).1.1.1=n∧(q3 Yp k).1.2.1.1=r0+1∧(q3 Yp k).1.2.2.1=2) ∧
  (s=2 → (q3 Yp k).1.1.1=n-1 - r0∧(q3 Yp k).1.2.1.1=n∧(q3 Yp k).1.2.2.1=3) ∧
  (s=3 → (q3 Yp k).1.1.1=0∧(q3 Yp k).1.2.1.1=n-1-r0 ∧
   (q3 Yp k).1.2.2.1=0):=fun k r0 _ Ua=>by
  dsimp only[qB,q3];refine ⟨fun hs=>?_,fun hs=>?_,fun hs=>?_,fun hs=>?_⟩
  · rw[hs] at Ua;rw[dif_pos (by omega)];exact ⟨by dsimp;omega,rfl,rfl⟩
  · rw[hs] at Ua;rw[dif_neg (by omega),dif_pos (by omega)]
    exact ⟨rfl,by dsimp;omega,rfl⟩
  · rw[hs] at Ua;rw[dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    exact ⟨by dsimp;omega,rfl,za⟩
  · rw[hs] at Ua;rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
    exact ⟨rfl,by dsimp;omega,rfl⟩
 have Ja : rp < n - 1:=k_ _ (by omega)
 have Ub:=CB ⟨2*i.1.1,by omega⟩ rp Ja (by dsimp only;rw[ym];omega)
 obtain ⟨rq,AM⟩ : ∃ m:ℕ,m=if WY then rp+1 else rp - 1:=⟨_,rfl⟩
 have erq : (WY=true → rq=rp+1)∧(WY=false → rq=rp-1) :=
  ⟨fun g=>AM.trans (if_pos g),fun g=>AM.trans (by simp[g])⟩
 have Jb : rq < n - 1:=by
  cases g : WY<;>[have:=erq.2 g;have:=erq.1 g]<;>(clear_value rp s;omega)
 have X9 : 2*q.1+1=s*(n-1)+rq:=by
  have Bo:=h_ (2*q.1+1) (n-1);rw[Xy.1,Xy.2,← AM,mul_comm (n-1)] at Bo;exact Bo.symm
 have A8:=CB ⟨2*q.1+1,by omega⟩ rq Jb X9;clear CB X9 AM Xy ym QI AE AT;clear_value rp s
 have y5 : 1 ≤ rp+1∧rp+2 ≤ n∧1 ≤ n-1 - rp∧n-rp ≤ n:=by omega
 have y4 : 1 ≤ rq+1∧rq+2 ≤ n∧1 ≤ n-1 - rq∧n-rq ≤ n:=by omega
 have y7 : (s=0 → rp % 2=0)∧(s=1 → (n+rp) % 2=1) ∧
  (s=2 → (n+(n-1-rp)) % 2=1)∧(s=3 → (n-1-rp) % 2=0) :=
  ⟨fun hs=>by rw[hs] at AP;omega,fun hs=>by rw[hs] at AP;omega,
   fun hs=>by rw[hs] at AP;omega,fun hs=>by rw[hs] at AP;omega⟩
 clear AP;change qI (qL Yq WY w) (qL Yq WY b) ∧ -(qF (qL Yq WY w) (qL Yq WY b) *
  qF b (qL Yq WY b)*qF (qL Yq WY w) w)=_
 generalize CD : b = b0;generalize hw0 : w = w0
 dsimp only[b,xM] at CD;dsimp only[w,xT] at hw0;rw[CD] at Ub;rw[hw0] at A8;clear CD hw0 x y b w q
 exact vZ Yq WY s rp rq (by omega) Bu A7 y5 y4 erq y7 b0 w0 Ub A8
private lemma v6 {α β : Type} [Fintype α] [DecidableEq α]
 [Fintype β] [DecidableEq β] (aB aY cY Wo : α → ℝ) (aR : β → ℝ) (K : α → α → ℝ)
 (C : Matrix β (α ⊕ α) ℝ) (Fc : ∀ r, aR r * aR r = 1) (F1 : ∀ i, aB i * aB i = 1)
 (D7 : ∀ i, aY i * aY i = 1) (G9 : ∀ i, cY i * cY i = 1)
 (GT : ∀ i, -(cY i * aB i * aY i) = Wo i) :
 |(fromBlocks (fromBlocks (diagonal aB) (of K)
  (diagonal cY) (diagonal aY)) 0 C (diagonal aR)).det| =
  |(1 + of fun i j : α => Wo i * K i j).det| := by
 have UE : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ),
  (∀ x,f x*f x=1) → |(diagonal f).det| = 1:=fun f hf=>by
  rw[det_diagonal,abs_prod];refine prod_eq_one fun x _=>?_
  rcases sq_eq_one_iff.mp (show f x^2=1 by rw[sq];exact hf x) with g|g <;>
    (rw[g];norm_num)
 have hm : diagonal aY*diagonal aY=1:=by
  rw[Matrix.diagonal_mul_diagonal];ext i j;simp only[diagonal_apply,one_apply,D7]
 let _ : Invertible (diagonal aY):=⟨diagonal aY,hm,hm⟩
 rw[Matrix.det_fromBlocks_zero₁₂,abs_mul,UE aR Fc,mul_one]
 rw[Matrix.det_fromBlocks₂₂,abs_mul,UE aY D7,one_mul];change |(_ - _*diagonal aY*_).det| = _
 let d : α → ℝ:=fun i=>aY i*cY i
 have hd : ∀ i,d i*d i=1:=fun i=>by
  calc aY i * cY i * (aY i * cY i) = (aY i * aY i) * (cY i * cY i):=by ring
    _ = 1:=by rw[D7 i,G9 i,mul_one]
 have KY : (diagonal aB*diagonal d)*(diagonal aB-of K*diagonal aY*diagonal cY) *
  diagonal d=1+of fun i j : α => Wo i*K i j:=by
  ext i j;simp only[Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul,Matrix.mul_diagonal,
   Matrix.sub_apply,Matrix.add_apply,one_apply,diagonal_apply,of_apply, ← GT]
  by_cases Yy : i=j
  · subst Yy;simp only[↓reduceIte]
    refine Eq.trans
      (b:=(d i*d i)*(aB i*aB i)-cY i*aB i*aY i*K i i*(d i*d i))
      (by dsimp only[d];ring) (by rw[hd i,F1 i];ring)
  · simp only[Yy,↓reduceIte]
    refine Eq.trans (b:=-(cY i*aB i*aY i)*K i j*(d j*d j))
      (by dsimp only[d];ring) (by rw[hd j];ring)
 have he:=c_ (fun M => |M.det|) KY
 simp only[det_mul,abs_mul,UE d hd,UE aB F1,one_mul,mul_one] at he;exact he
private lemma v7 {n : ℕ} (Yq : 1 ≤ n) (Yp : 3 ≤ n) (hA : IsUnit (qS n).det) (G : xt n) (Wo : ↥G → ℝ)
 (T : Finset (D_ n)) (WY : Bool) (Wg : ↥G → xo n)
 (QT : Injective Wg)
 (QC : ∀ i : ↥G,
  let b := (xM Yp i.1).1.1; let w := (xT Yp (Wg i)).1.1;let x := qL Yq WY b; let y := qL Yq WY w
  qI y x ∧ -(qF y x * qF b x * qF y w) = Wo i)
 (CL : ∀ M : D_ n, (∃ I : Finset ↥G, q5 Yp M = I.image qy ∧ xB Yp M = I.image Wg ∧
  (I = ∅ → ∀ b : q2 n, (qH M b.1).1 = qL Yq WY b.1.1)) →
  M ∈ T) :
 |(qS n).det| *
  |(1 + of fun i j : ↥G => Wo i * qC Yp i.1 (Wg j)).det| ≤ (T.card : ℝ) := by
 have QA:=zX Yq WY;let Zs : q2 n ≃ zN n :=
  { toFun:=fun b=>⟨⟨qL Yq WY b.1.1,by
      have:=zA (QA b.1.1).2.1;have:=b.1.2;omega⟩,
      by have:=(QA b.1.1).2.2;rw[b.2] at this;exact this⟩
    invFun:=fun w=>⟨⟨qL Yq WY w.1.1,by
      have:=zA (QA w.1.1).2.1;have:=w.1.2;omega⟩,
      by have:=(QA w.1.1).2.2;rw[w.2] at this;exact this⟩
    left_inv:=fun b=>s_ (s_ (QA b.1.1).1)
    right_inv:=fun w=>s_ (s_ (QA w.1.1).1) }
 obtain ⟨W0,UO,AG⟩ : ∃ W0 : q2 n ≃ zN n, (∀ b,(W0 b).1.1=qL Yq WY b.1.1) ∧
  (∀ w,(W0.symm w).1.1=qL Yq WY w.1.1) :=
  ⟨Zs,fun _=>rfl,fun _=>rfl⟩
 clear Zs;let W8 : ↥G → q2 n:=fun i=>xM Yp i.1
 let W5 : ↥G → q2 n:=fun i=>W0.symm (xT Yp (Wg i))
 have yG : Injective W8:=fun _ _ h=>s_ (jZ Yp h)
 have Qo : Injective W5:=fun _ _ h=>QT (kI Yp (W0.symm.injective h))
 have y9 : ∀ i j : ↥G,W8 i≠W5 j:=fun i j h=>by
  have he : W0 (W8 i)=xT Yp (Wg j):=by
   simpa [W5] using c_ W0 h
  have hc : (W0 (W8 i)).1.1=q3 Yp ⟨2*(Wg j).1+1,by omega⟩:=c_ (fun w : zN n=>w.1.1) he
  have wp:=(QA (W8 i).1.1).2.1;rw[← UO (W8 i),hc] at wp;have CB : ∀ k : xn n,let c:=q3 Yp k
   (c.1.2.2.1=0∧c.1.1.1=0∧1 ≤ c.1.2.1.1∧c.1.2.1.1 < n) ∨
   (c.1.2.2.1=1∧c.1.2.1.1=0∧1 ≤ c.1.1.1∧c.1.1.1 < n) ∨
   (c.1.2.2.1=2∧c.1.1.1=n∧1 ≤ c.1.2.1.1∧c.1.2.1.1 < n) ∨
   (c.1.2.2.1=3∧c.1.2.1.1=n∧1 ≤ c.1.1.1∧c.1.1.1 < n):=fun k=>by
   have:=k.2
   dsimp only[qB,q3];split_ifs<;>(dsimp only[za];omega)
  have h1:=CB ⟨2*i.1.1,by omega⟩;have h2:=CB ⟨2*(Wg j).1+1,by omega⟩
  change qI (q3 Yp ⟨2*i.1.1,_⟩) _ at wp;dsimp only[qI] at wp;simp only[ext_iff] at wp
  dsimp only at h1 h2;omega
 let SB : Finset (q2 n):=univ.image W8
 let SY : Finset (q2 n):=univ.image W5
 let YB : Finset (q2 n):=(univ \ SB) \ SY
 let W9 : Type:=↥YB
 have Xa : ∀ i,W8 i ∈ SB:=fun i=>X_ _ (w_ i)
 have ZA : ∀ i,W5 i ∈ SY:=fun i=>X_ _ (w_ i)
 have X2 : ∀ i,W5 i ∉ SB:=fun i h=>by
  rcases i_ h with ⟨j,_,e⟩;exact y9 j i e
 let Qn : (↥G ⊕ ↥G) ⊕ W9 ≃ q2 n :=
  { toFun:=fun | inl (inl i)=>W8 i | inl (inr i)=>W5 i | inr r=>r.1
    invFun:=fun x =>
      if h1 : x ∈ SB then inl (inl (i_ h1).choose)
      else if h2 : x ∈ SY then inl (inr (i_ h2).choose)
      else inr ⟨x,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨w_ _,h1⟩,h2⟩⟩
    left_inv:=fun z=>by
      rcases z with (i|i) | r
      · dsimp only;rw[dif_pos (Xa i)]
        exact c_ _ (c_ _ (yG (i_ (Xa i)).choose_spec.2))
      · dsimp only;rw[dif_neg (X2 i),dif_pos (ZA i)]
        exact c_ _ (c_ _ (Qo (i_ (ZA i)).choose_spec.2))
      · rcases mem_sdiff.mp r.2 with ⟨h1,h2⟩
        dsimp only;rw[dif_neg (mem_sdiff.mp h1).2,dif_neg h2]
    right_inv:=fun x=>by
      dsimp only;by_cases h1 : x ∈ SB
      · rw[dif_pos h1];exact (i_ h1).choose_spec.2
      · by_cases h2 : x ∈ SY
        · rw[dif_neg h1,dif_pos h2];exact (i_ h2).choose_spec.2
        · rw[dif_neg h1,dif_neg h2] }
 obtain ⟨W3,U0,U1,C4⟩ : ∃ W3 : (↥G ⊕ ↥G) ⊕ W9 ≃ q2 n,
  (∀ i,W3 (inl (inl i))=W8 i)∧(∀ i,W3 (inl (inr i))=W5 i) ∧
  (∀ r,W3 (inr r)=r.1):=⟨Qn,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
 clear Qn Xa ZA X2;let wm : qR n → xC n → Prop:=fun b w =>
  if qQ b.1=true then qQ w.1=true ∨ ∃ i : ↥G,b.1=(qJ Yp (Wg i)).1.1∧w=(W0 (W5 i)).1
  else if qQ w.1=true then ∃ i : ↥G,b=(W8 i).1∧w.1=(qT Yp i.1).1.1
  else (∃ x : q2 n,b=x.1∧w=(W0 x).1)∨(∃ i : ↥G,b=(W5 i).1∧w=(W0 (W8 i)).1)
 let _ : ∀ b w,Decidable (wm b w):=fun _ _=>J_ _
 let _ : DecidableEq W9:=Subtype.instDecidableEq
 have XF : ∀ {b : qR n} {w : xC n}, qQ b.1=true → qQ w.1=false → wm b w →
  ∃ i : ↥G,b.1=(qJ Yp (Wg i)).1.1∧w=(W0 (W5 i)).1:=fun hb hw h=>by
  dsimp only[wm] at h;rw[if_pos hb] at h;exact h.resolve_left (b_ hw)
 have QW : ∀ {b : qR n} {w : xC n}, qQ b.1=false → qQ w.1=true → wm b w →
  ∃ i : ↥G,b=(W8 i).1∧w.1=(qT Yp i.1).1.1:=fun hb hw h=>by
  dsimp only[wm] at h;rwa [if_neg (b_ hb),if_pos hw] at h
 have QL : ∀ {b : qR n} {w : xC n}, qQ b.1=false → qQ w.1=false → wm b w →
  (∃ x : q2 n,b=x.1∧w=(W0 x).1) ∨
   (∃ i : ↥G,b=(W5 i).1∧w=(W0 (W8 i)).1):=fun hb hw h=>by
  dsimp only[wm] at h
  rwa [if_neg (b_ hb),if_neg (b_ hw)] at h
 have wr : (u_ fun M : D_ n => ∀ b : qR n,wm b (qH M b)) ⊆ T:=by
  intro M hM;have Yw:=(m_ hM).2;let I : Finset ↥G:=u_ fun i=>qQ (qH M (W8 i).1).1=true
  have Br : q5 Yp M=I.image qy:=by
   ext p;simp only[q5,I,mem_image,xx];change s(qA (xM Yp p).1.1, qA (qT Yp p).1.1) ∈ M.1 ↔ _
   rw[← xQ M (xM Yp p).1 (qT Yp p).1];refine ⟨fun he=>?_,fun ⟨i,hi,hp⟩ => ?_⟩
   · rcases QW (xM Yp p).2 (qT Yp p).2 (he▸Yw (xM Yp p).1)
       with ⟨i,hi,_⟩
     have BA : i.1=p:=jZ Yp (s_ hi.symm)
     exact ⟨i,by rw[← hi,he];exact (qT Yp p).2,BA⟩
   · subst hp;rcases QW (W8 i).2 hi (Yw (W8 i).1) with ⟨i',GS,hw⟩
     exact s_ (yG (s_ GS.symm)▸hw)
  have Qk : ∀ i : ↥G,qH M (W5 i).1=(W0 (W8 i)).1 ↔ i ∈ I:=fun i=>by
   refine ⟨fun hy=>(xz (?_)),fun hi=>?_⟩
   · by_contra At
     rcases QL (W8 i).2 (e_ At) (Yw (W8 i).1) with
       ⟨x,hx,hw⟩ | ⟨j,hj,_⟩
     · rw[show x=W8 i from s_ hx.symm,← hy] at hw
       exact y9 i i (s_ ((qH M).injective hw))
     · exact y9 i j (s_ hj)
   · have UK:=(m_ hi).2
     set Vk:=(qH M).symm (W0 (W8 i)).1;have hb₀w : qH M Vk=(W0 (W8 i)).1 :=
       (qH M).apply_symm_apply _
     by_cases A5 : qQ Vk.1=true
     · rcases XF A5 (W0 (W8 i)).2 (hb₀w▸Yw Vk) with ⟨j,_,hw⟩
       exact absurd (W0.injective (s_ hw.symm)) (y9 i j).symm
     · rcases QL (e_ A5) (W0 (W8 i)).2 (hb₀w▸Yw Vk) with
         ⟨x,hx,hw⟩ | ⟨j,hj,hw⟩
       · rw[show x=W8 i from W0.injective (s_ hw.symm)] at hx
         rw[← hx,hb₀w,(W0 (W8 i)).2] at UK;cases UK
       · rw[yG (W0.injective (s_ hw.symm))] at hj
         rwa [hj] at hb₀w
  have Uj : xB Yp M=I.image Wg:=by
   ext q;simp only[xB,mem_image,xx];change s(qA (xT Yp q).1.1, qA (qJ Yp q).1.1) ∈ M.1 ↔ _
   rw[xg,← xQ M (qJ Yp q).1 (xT Yp q).1];refine ⟨fun he=>?_,fun ⟨i,hi,hq⟩ => ?_⟩
   · rcases XF (qJ Yp q).2 (xT Yp q).2 (he▸Yw (qJ Yp q).1)
       with ⟨i,_,hw⟩
     have Es : Wg i=q:=kI Yp (s_ (by
       rw[show W0 (W5 i)=xT Yp (Wg i) from W0.apply_symm_apply _] at hw;exact hw.symm))
     refine ⟨i,(Qk i).mp ?_,Es⟩
     have Ku : qH M (W5 i).1≠(W0 (W5 i)).1:=fun hy=>by
       rw[show W0 (W5 i)=xT Yp q by rw[← Es];exact W0.apply_symm_apply _, ← he] at hy
       have:=(W5 i).2;rw[(qH M).injective hy,(qJ Yp q).2] at this;cases this
     by_cases F5 : qQ (qH M (W5 i).1).1=true
     · rcases QW (W5 i).2 F5 (Yw (W5 i).1) with ⟨j,hj,_⟩
       exact absurd (s_ hj.symm) (y9 j i)
     · rcases QL (W5 i).2 (e_ F5) (Yw (W5 i).1) with
         ⟨x,hx,Cm⟩ | ⟨j,hj,Cm⟩
       · exact absurd (s_ hx.symm▸Cm) Ku
       · exact Qo (s_ hj.symm)▸Cm
   · subst hq;have hy:=(Qk i).mpr hi
     set Vk:=(qH M).symm (W0 (W5 i)).1;have hb₀w : qH M Vk=(W0 (W5 i)).1 :=
       (qH M).apply_symm_apply _
     by_cases A5 : qQ Vk.1=true
     · rcases XF A5 (W0 (W5 i)).2 (hb₀w▸Yw Vk) with ⟨j,hb,hw⟩
       have Xg : Vk=(qJ Yp (Wg i)).1:=s_ (Qo (W0.injective (s_ hw.symm))▸hb)
       rw[← Xg,hb₀w];exact c_ qy (W0.apply_symm_apply _)
     · rcases QL (e_ A5) (W0 (W5 i)).2 (hb₀w▸Yw Vk) with
         ⟨x,hx,hw⟩ | ⟨j,_,hw⟩
       · rw[← show Vk=(W5 i).1 from (W0.injective (s_ hw.symm))▸hx, hb₀w] at hy
         exact absurd (W0.injective (s_ hy.symm)) (y9 i i)
       · exact absurd (W0.injective (s_ hw.symm)) (y9 j i)
  refine CL M ⟨I,Br,Uj,fun FO x=>?_⟩
  have Ky : qQ (qH M x.1).1=false:=e_ fun h=>by
   rcases QW x.2 h (Yw x.1) with ⟨i,hx,_⟩;exact notMem_empty i (FO▸(xz (hx▸h)))
  rcases QL x.2 Ky (Yw x.1) with ⟨x',EY,hw⟩|⟨i,EY,hw⟩
  · rw[hw,show x' = x from s_ EY.symm];exact UO x
  · exact (notMem_empty i (FO▸(Qk i).mp (s_ EY▸hw))).elim
 clear XF QW QL;let yg : qD n ⊕ ((↥G ⊕ ↥G) ⊕ W9) ≃ qR n :=
  (sumCongr (Equiv.refl _) W3).trans (j8 n)
 let yd : qD n ⊕ ((↥G ⊕ ↥G) ⊕ W9) ≃ xC n:=(sumCongr (qK n) (W3.trans W0)).trans (j9 n)
 let _ : DecidableEq (qD n ⊕ ((↥G ⊕ ↥G) ⊕ W9)):=instDecidableEqSum
 have j6 : |(of fun x y : qD n ⊕ ((↥G ⊕ ↥G) ⊕ W9) =>
  if wm (yg x) (yd y) then qF (yg x).1 (yd y).1 else 0).det| ≤
  (T.card:ℝ):=by
  rw[← ki Yq yg yd wm]
  exact_mod_cast card_le_card wr
 clear wr CL;let B : Matrix (qD n) ((↥G ⊕ ↥G) ⊕ W9) ℝ:=fun a u =>
  match u with | inl (inr j)=>if a=qJ Yp (Wg j) then 1 else 0 | _=>0
 let C : Matrix ((↥G ⊕ ↥G) ⊕ W9) (qD n) ℝ:=fun u a =>
  match u with
  | inl (inl i)=>if qK n a=qT Yp i.1 then 1 else 0
  | _=>0
 let aB : ↥G → ℝ:=fun i=>qF (W8 i).1.1 (W0 (W8 i)).1.1
 let aY : ↥G → ℝ:=fun i=>qF (W5 i).1.1 (W0 (W5 i)).1.1
 let cY : ↥G → ℝ:=fun i=>qF (W5 i).1.1 (W0 (W8 i)).1.1
 let aR : W9 → ℝ:=fun r=>qF r.1.1.1 (W0 r.1).1.1
 let D : Matrix ((↥G ⊕ ↥G) ⊕ W9) ((↥G ⊕ ↥G) ⊕ W9) ℝ:=fun u v =>
  match u,v with
  | inl (inl i),inl (inl j)=>if i=j then aB i else 0
  | inl (inr i),inl (inl j)=>if i=j then cY i else 0
  | inl (inr i),inl (inr j)=>if i=j then aY i else 0
  | inr WO,inr WP=>if WO=WP then aR WO else 0
  | _,_=>0
 have Qx : (of fun x y : qD n ⊕ ((↥G ⊕ ↥G) ⊕ W9) =>
  if wm (yg x) (yd y) then qF (yg x).1 (yd y).1 else 0) =
  fromBlocks (qS n) B C D:=by
  have Qp : ∀ {x y : q2 n},(W0 x).1=(W0 y).1 → x=y :=
   fun h=>W0.injective (s_ h)
  have VC : ∀ u v : (↥G ⊕ ↥G) ⊕ W9, wm (W3 u).1 (W0 (W3 v)).1 ↔ u=v ∨
   ∃ k : ↥G,u=inl (inr k)∧v=inl (inl k):=fun u v=>by
   dsimp only[wm];rw[if_neg (b_ (W3 u).2), if_neg (b_ (W0 _).2)];exact ⟨fun h=>h.elim
    (fun ⟨_,hx,hw⟩ => A_ (W3.injective ((s_ hx).trans (Qp hw.symm))))
    (fun ⟨k,hx,hw⟩ => B_ ⟨k,W3.injective ((s_ hx).trans (U1 k).symm),
     W3.injective ((Qp hw).trans (U0 k).symm)⟩),
    fun h=>h.elim (fun e=>e▸A_ ⟨_,rfl,rfl⟩)
     fun ⟨k,e1,e2⟩ => by subst e1 e2;rw[U1,U0];exact B_ ⟨k,rfl,rfl⟩⟩
  ext (a | u) (a' | v)
  · change (if wm a.1 (qK n a').1 then qF a.1.1 (qK n a').1.1
      else 0)=qF a.1.1 (qK n a').1.1
    exact if_pos (by dsimp only[wm];rw[if_pos a.2];exact A_ (qK n a').2)
  · change (if wm a.1 (W0 (W3 v)).1 then qF a.1.1 (W0 (W3 v)).1.1 else 0)=B a v
    have yE : wm a.1 (W0 (W3 v)).1 ↔ ∃ j : ↥G,v=inl (inr j)∧a=qJ Yp (Wg j):=by
      dsimp only[wm];rw[if_pos a.2];simp only[(W0 _).2,qa,false_or]
      exact ⟨fun ⟨j,hb,hw⟩ => ⟨j,W3.injective ((Qp hw).trans (U1 j).symm),s_ (s_ hb)⟩,
        fun ⟨j,hv,ha⟩ => by subst hv ha;rw[U1];exact ⟨j,rfl,rfl⟩⟩
    rcases v with (j|j) | WP<;>simp only[yE,B,reduceCtorEq,false_and,exists_false,
      ↓reduceIte,inl.injEq,inr.injEq,exists_eq_left']
    split_ifs with ha
    · subst ha;have : (W0 (W5 j)).1.1=q3 Yp ⟨2*(Wg j).1+1,by omega⟩:=by
        simp only[W5,qf];rfl
      rw[U1,this,jX];exact (xK Yp _).2.2.2.2
    · rfl
  · change (if wm (W3 u).1 (qK n a').1 then qF (W3 u).1.1 (qK n a').1.1 else 0)=C u a'
    have yE : wm (W3 u).1 (qK n a').1 ↔ ∃ i : ↥G,u=inl (inl i)∧qK n a' = qT Yp i.1:=by
      dsimp only[wm];rw[if_neg (b_ (W3 u).2), if_pos (qK n a').2]
      exact ⟨fun ⟨i,hb,hw⟩ => ⟨i,W3.injective ((s_ hb).trans (U0 i).symm), s_ (s_ hw)⟩,
        fun ⟨i,hu,ha⟩ => by subst hu;rw[U0,ha];exact ⟨i,rfl,rfl⟩⟩
    rcases u with (i|i) | WO<;>simp only[yE,C,reduceCtorEq,false_and,exists_false,
      ↓reduceIte,inl.injEq,exists_eq_left']
    split_ifs with ha
    · rw[U0,ha];exact (xK Yp _).2.2.2.2
    · rfl
  · change (if wm (W3 u).1 (W0 (W3 v)).1 then qF (W3 u).1.1 (W0 (W3 v)).1.1 else 0)=D u v
    simp only[VC u v];rcases u with (i|i) | WO<;>rcases v with (j|j) | WP <;>
      simp only[D,U0,U1,C4,inl.injEq,inr.injEq,reduceCtorEq,
        and_false,false_and,exists_false,or_false,false_or,exists_eq_left',or_self, ↓reduceIte]
    · by_cases h : i=j;· rw[if_pos h,if_pos h,h]
      · rw[if_neg h,if_neg h]
    · by_cases h : i=j;· rw[if_pos h.symm,if_pos h,h]
      · rw[if_neg (Ne.symm h),if_neg h]
    · by_cases h : i=j;· rw[if_pos h,if_pos h,h]
      · rw[if_neg h,if_neg h]
    · by_cases h : WO=WP;· rw[if_pos h,if_pos h,h]
      · rw[if_neg h,if_neg h]
 obtain ⟨Ww,Ui,BF⟩ : ∃ Ww : Matrix (qD n) (qD n) ℝ,
  (∀ i j,-Ww ((qK n).symm (qT Yp i)) (qJ Yp j)=qC Yp i j) ∧
  |(qS n).det| * |(D - C*Ww*B).det| ≤ (T.card:ℝ) :=
  ⟨(qS n)⁻¹,fun _ _=>rfl,by
   let _ : Invertible (qS n):=Matrix.invertibleOfIsUnitDet (qS n) hA
   rwa [Qx,Matrix.det_fromBlocks₁₁,abs_mul] at j6⟩
 clear Qx j6 yg yd;refine le_trans (H_ (c_ (|(qS n).det| * ·) ?_)) BF
 obtain ⟨K,hK⟩ : ∃ K : ↥G → ↥G → ℝ,∀ i j,K i j=qC Yp i.1 (Wg j):=⟨_,fun _ _=>rfl⟩
 simp_rw [← hK];let Vh : Matrix (↥G ⊕ ↥G) (↥G ⊕ ↥G) ℝ:=fromBlocks (diagonal aB) (of K)
  (diagonal cY) (diagonal aY)
 have Jr : D - C*Ww*B=fromBlocks Vh 0 0 (diagonal aR):=by
  have ZW : ∀ u v,(C*Ww*B) u v =
   match u,v with
   | inl (inl i),inl (inr j) => -K i j
   | _,_=>0:=fun u v=>by
   rw[qx,mul_apply];rcases u with (i|i) | WO
   swap;· exact qh fun _ _=>zero_mul _
   swap;· exact qh fun _ _=>zero_mul _
   rcases v with (j|j) | WP
   · exact qh fun _ _=>mul_eq_zero_of_right _ (by
         rw[mul_apply];exact qh fun _ _=>mul_zero _)
   swap
   · exact qh fun _ _=>mul_eq_zero_of_right _ (by
         rw[mul_apply];exact qh fun _ _=>mul_zero _)
   simp only[C,ite_mul,one_mul,zero_mul];rw[sum_eq_single ((qK n).symm (qT Yp i.1))
    (fun a _ Ys=>if_neg fun e=>Ys (by rw[← e,(qK n).symm_apply_apply]))
    (fun h=>absurd (w_ _) h)]
   rw[if_pos ((qK n).apply_symm_apply _),mul_apply]
   simp only[B,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte, hK,← Ui,neg_neg]
  clear Ui;ext u v;rw[Matrix.sub_apply,ZW]
  rcases u with (i|i) | WO<;>rcases v with (j|j) | WP <;>
   dsimp only[D,Vh,fromBlocks,of_apply] <;>
   first | exact sub_zero _ | exact (zero_sub _).trans (neg_neg _)
 rw[Jr];dsimp only[Vh];symm;exact v6 aB aY cY Wo aR K 0
  (fun r=>by
   dsimp only[aR];rw[UO,← sq];exact sq_eq_one_iff.mpr (z9 (QA r.1.1.1).2.1))
  (fun i=>by
   dsimp only[aB];rw[UO,← sq];exact sq_eq_one_iff.mpr (z9 (QA (W8 i).1.1).2.1))
  (fun i=>by
   dsimp only[aY];rw[UO,← sq];exact sq_eq_one_iff.mpr (z9 (QA (W5 i).1.1).2.1))
  (fun i=>by
   have hy : (W5 i).1.1=qL Yq WY (xT Yp (Wg i)).1.1:=AG _
   dsimp only[cY];rw[hy,UO,← sq];exact sq_eq_one_iff.mpr (z9 (QC i).1))
  (fun i=>by
   have hy : (W5 i).1.1=qL Yq WY (xT Yp (Wg i)).1.1:=AG _
   have HL : (W0 (W5 i)).1.1=(xT Yp (Wg i)).1.1:=by
    simp only[W5,qf]
   dsimp only[cY,aB,aY];rw[HL,hy,UO];exact (QC i).2)
private lemma v8 {n : ℕ} (hn : 2400 ≤ n) (hA : IsUnit (qS n).det) :
 let Yq : 1 ≤ n := by omega
 let Yp : 3 ≤ n:=by omega
 let G:=xW n;let Wo : ↥G → ℝ:=fun i=>if (2*i.1.1)/(n-1)<2 then -1 else 1
 let x0 : Finset (D_ n):=u_ fun M=>q6 Yq M.1<2*n
 let x4 : Finset (D_ n):=u_ fun M=>2*n ≤ q6 Yq M.1
 (|(qS n).det| *
  |(1+of fun i j : ↥G=>Wo i*qC Yp i.1 j.1).det| ≤ (x0.card:ℝ)) ∧
 (|(qS n).det| *
  |(1+of fun i j : ↥G =>
   Wo i*qC Yp i.1 ⟨j.1.1-1,by have:=(zT hn).2.2 j.1 j.2;omega⟩).det| ≤
  (x4.card:ℝ)):=by
 intro Yq Yp G Wo x0 x4;obtain ⟨Ak,_,QI⟩:=zT hn;have yH:=fun (WY:Bool) (i : ↥G)=>v5 hn WY i
 have yr : ∀ (WY:Bool) (M : D_ n), (∀ b : q2 n,(qH M b.1).1=qL Yq WY b.1.1) →
  q6 Yq M.1=q6 Yq (x6 Yq WY).1:=fun WY M AZ=>by
  dsimp only[q6];refine C_ fun t _=>?_
  dsimp only[qN,xF];set Vn:=(q8 Yq t).1;set Vo:=(q8 Yq t).2
  have X4 : qI Vn Vo∧qQ Vn=false∧qQ Vo=false:=by
   dsimp only[Vn,Vo,q8];split_ifs<;>refine ⟨?_,
    e_ fun h=>by have:=(q7 _).mp h;dsimp at this;omega,
    e_ fun h=>by have:=(q7 _).mp h;dsimp at this;omega⟩
   all_goals first
    | exact B_ (A_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩)
    | exact B_ (B_ ⟨rfl,A_ ⟨rfl,rfl,rfl⟩⟩)
    | exact B_ (A_ ⟨rfl,B_ ⟨rfl,rfl,rfl⟩⟩)
    | exact B_ (B_ ⟨rfl,B_ ⟨rfl,rfl,rfl⟩⟩)
  rcases X4 with ⟨wp,AE,AT⟩;have yE : s(qA Vn,qA Vo) ∈ M.1 ↔ s(qA Vn,qA Vo) ∈ (x6 Yq WY).1:=by
   have hp:=zA wp;by_cases AY : Q_ Vn=0
   · let bb : q2 n:=⟨⟨Vn,AY⟩,AE⟩
     let bw : xC n:=⟨Vo,by omega⟩
     rw[← xQ M bb.1 bw,Subtype.ext_iff,AZ bb, ← k0 Yq WY Vn Vo]
   · let bb : q2 n:=⟨⟨Vo,by omega⟩,AT⟩
     let bw : xC n:=⟨Vn,by omega⟩
     rw[xg,← xQ M bb.1 bw,Subtype.ext_iff,AZ bb, ← k0 Yq WY Vo Vn]
  exact if_congr (by simp only[show s(qA (q8 Yq t).1, qA (q8 Yq t).2)=s(qA Vn,qA Vo) from rfl,
    yE]) rfl rfl
 refine ⟨?_,?_⟩
 · exact v7 Yq Yp hA G Wo x0 true qy Subtype.val_injective (fun i=>⟨(yH true i).1,(yH true i).2⟩)
     fun M ⟨I,Br,Uj,B3⟩ => n_ ⟨w_ _,by
       by_cases hI : I = ∅
       · rw[yr true M (B3 hI),kq];omega
       · obtain ⟨_,_,GF,C2,yU,_,_⟩:=jQ Yp M
         have HI : 1 ≤ I.card∧I.card≤2*n-8 :=
           ⟨Finset.Nonempty.card_pos (nonempty_iff_ne_empty.mpr hI),
            (card_le_univ I).trans (by rw[card_coe];exact Ak)⟩
         rw[Br,Uj,sum_image (fun _ _ _ _ h=>s_ h), sum_image (fun _ _ _ _ h=>s_ h),← qd] at yU
         simp only[show ∀ x : ↥G,2*(x.1.1:ℤ)+1 - 2*(x.1.1:ℤ)=1 from
           fun _=>by ring,xy,mul_one] at yU
         have h1 : (I.card:ℤ) % (2*((2*(n-1):ℕ):ℤ))=(I.card:ℤ) :=
           emod_eq_of_lt (by omega) (by push_cast;omega)
         rw[h1] at yU;set L':=∑ k,qN Yq M.1 (q4 Yp k);by_cases EG : L' = 4*(n-1)
         · rw[EG,show ((4*(n-1):ℕ):ℤ)=2*((2*(n-1):ℕ):ℤ) by
             push_cast;ring,Int.emod_self] at yU;omega
         · rw[emod_eq_of_lt (by omega) (by push_cast;omega)] at yU;omega⟩
 · let Wt : ↥G → xo n :=
     fun j=>⟨j.1.1-1,by have:=(zT hn).2.2 j.1 j.2;omega⟩
   have QT : Injective Wt:=fun a b h=>s_ (f_ (by
     have:=QI a.1 a.2;have:=QI b.1 b.2;have:=xw h;
       dsimp[Wt] at this;omega))
   exact v7 Yq Yp hA G Wo x4 false Wt QT
     (fun i=>⟨(yH false i).1,(yH false i).2⟩)
     fun M ⟨I,Br,Uj,B3⟩ => n_ ⟨w_ _,by
       by_cases hI : I = ∅
       · rw[yr false M (B3 hI),kr];omega
       · obtain ⟨_,Ec,_,C2,yU,_,_⟩:=jQ Yp M
         have HI : 1 ≤ I.card∧I.card≤2*n-8 :=
           ⟨Finset.Nonempty.card_pos (nonempty_iff_ne_empty.mpr hI),
            (card_le_univ I).trans (by rw[card_coe];exact Ak)⟩
         rw[Br,Uj,sum_image (fun _ _ _ _ h=>s_ h), sum_image (fun _ _ _ _ h=>QT h),← qd] at yU
         have Qf : ∀ x ∈ I,2*((Wt x).1:ℤ)+1 - 2*(x.1.1:ℤ) = -1:=fun x _=>by
           have:=QI x.1 x.2;dsimp[Wt];omega
         rw[C_ Qf,xy] at yU;set M0:ℤ:=2*((2*(n-1):ℕ):ℤ)
         have h1 : ((I.card:ℤ)*(-1)) % M0=M0 - (I.card:ℤ):=by
           rw[show (I.card:ℤ)*(-1)=(M0 - (I.card:ℤ))+(-1)*M0 by ring,
               Int.add_mul_emod_self_right]
           exact emod_eq_of_lt (by dsimp[M0];omega) (by omega)
         rw[h1] at yU;set L':=∑ k,qN Yq M.1 (q4 Yp k);by_cases EG : L' = 4*(n-1)
         · rw[EG,show ((4*(n-1):ℕ):ℤ)=M0 by dsimp[M0];ring,
             Int.emod_self] at yU;dsimp[M0] at yU;omega
         · rw[emod_eq_of_lt (by omega) (by dsimp[M0];omega)] at yU
           dsimp[M0] at yU;omega⟩
private def vA (n : ℕ) : Matrix (qD n) (qD n) ℝ := fun i j =>
 if i.1.1.1.1=(qK n j).1.1.1.1∧i.1.1.1.2.1=(qK n j).1.1.1.2.1 then qF i.1.1 (qK n j).1.1
 else 0
private noncomputable def qU (n : ℕ) : Matrix (qD n) (qD n) ℝ := (1 / 2 : ℝ) • (vA n).transpose
private def vB (n : ℕ) : Matrix (qD n) (qD n) ℝ := qS n - vA n
private noncomputable def v9 (n : ℕ) : Matrix (qD n) (qD n) ℝ := -(qU n * vB n)
private noncomputable def vd (n : ℕ) : ℕ → Matrix (qD n) (qD n) ℝ
 | 0 => 1
 | m + 1 => v9 n * vd n m
private lemma ve (n a b : ℕ) : vd n (a + b) = vd n a * vd n b := by
 induction a with
 | zero=>simp[vd]
 | succ a ih=>rw[Nat.succ_add,vd,vd,ih,qx]
private lemma vf (n m : ℕ) : vd n (m + 1) = vd n m * v9 n := by
 simpa [vd] using ve n m 1
private lemma vg (n m : ℕ) : vd n (m + 1) = v9 n * vd n m := rfl
private def qP {n : ℕ} (i : qD n) : qD n :=
 let c:=i.1.1;have hi:=(q7 c).mp i.2
 let c' : qB n:=⟨(c.1.1,c.1.2.1,⟨(c.1.2.2.1 + 2) % 4,by omega⟩),by
   dsimp[c] at hi ⊢;omega⟩
 ⟨⟨c',by have h:=i.1.2;dsimp only[Q_,c',c] at h ⊢;omega⟩, (q7 c').mpr hi⟩
private lemma z4 {n : ℕ} (i : qD n) : qP (qP i) = i := by
 apply Subtype.ext;apply Subtype.ext;apply s_;refine p_ rfl (p_ rfl (Fin.ext ?_))
 dsimp[qP];have:=i.1.1.1.2.2.2;omega
private lemma kC {n : ℕ} (i : qD n) : qP i ≠ i := fun h => by
 have:=c_ (fun x : qD n=>x.1.1.1.2.2.1) h
 dsimp[qP] at this;have:=i.1.1.1.2.2.2;omega
private lemma jA {n : ℕ} (i j : qD n) :
 vA n i j ≠ 0 → j = i ∨ j = qP i := by
 intro h;dsimp only[vA] at h
 by_cases hs : i.1.1.1.1=(qK n j).1.1.1.1∧i.1.1.1.2.1=(qK n j).1.1.1.2.1
 swap
 · exact absurd (if_neg hs) h
 have Xz : j.1.1.1.1=i.1.1.1.1:=hs.1.symm
 have X1 : j.1.1.1.2.1=i.1.1.1.2.1:=hs.2.symm
 have DO:=i.1.2;have EM:=j.1.2;dsimp only[Q_] at DO EM;rw[xw Xz,xw X1] at EM
 have:=i.1.1.1.2.2.2;have:=j.1.1.1.2.2.2
 have hd : j.1.1.1.2.2.1=i.1.1.1.2.2.1∨j.1.1.1.2.2.1=(i.1.1.1.2.2.1+2) % 4:=by omega
 rcases hd with h1|h2
 · exact A_ (s_ (s_ (s_
     (p_ Xz (p_ X1 (f_ h1))))))
 · exact B_ (s_ (s_ (s_
     (p_ Xz (p_ X1 (f_ h2))))))
private lemma kD {n : ℕ} (i : qD n) : vA n i i = 1 ∧ vA n (qP i) (qP i) = 1 ∧
 ((vA n i (qP i) = -1 ∧ vA n (qP i) i = 1) ∨ (vA n i (qP i) = 1 ∧ vA n (qP i) i = -1)) := by
 have hd:=zb _ i.1.1.1.2.2.2;simp only[vA,qK,Equiv.coe_fn_mk,qP,qF,qI, true_and,↓reduceIte,kl]
 rcases hd with h|h|h|h<;>(simp only[h];norm_num)
private lemma vh (n : ℕ) :
 vA n * qU n = 1 ∧ qU n * vA n = 1 := by
 have JG : ∀ (i : qD n) (f : qD n → ℝ), (∀ x,x≠i → x≠qP i → f x=0) →
  ∑ x : qD n,f x=f i+f (qP i):=fun i f hf=>by
  rw[← sum_subset (s₁:={i,qP i}) (subset_univ _)
   (fun x _ hx=>hf x (fun e=>hx (by simp[e])) (fun e=>hx (by simp[e]))),
   sum_pair (kC i).symm]
 obtain h1 : vA n*qU n=1:=by
  ext i j;simp only[qU,mul_apply,qn,qg, qb,one_apply];rw[JG i _ fun x h1 h2=>by
   have : vA n i x=0:=by_contra fun h=>(jA i x h).elim h1 h2
   rw[this,zero_mul]]
  obtain ⟨d1,d2,h3⟩:=kD i;by_cases Yy : j=i
  · subst Yy;rcases h3 with ⟨a,_⟩|⟨a,_⟩<;>rw[d1,a]<;>norm_num
  · by_cases Bc : j=qP i
    · subst Bc;rw[if_neg (kC i).symm]
      rcases h3 with ⟨a,b⟩|⟨a,b⟩<;>rw[d1,d2,a,b]<;>norm_num
    · have z1 : vA n j i=0:=by_contra fun h=>(jA j i h).elim
        (fun e=>Yy e.symm)
        (fun e=>Bc (by simpa [z4] using c_ qP e.symm))
      have z2 : vA n j (qP i)=0:=by_contra fun h=>(jA j (qP i) h).elim (fun e=>Bc e.symm)
        (fun e=>Yy (by simpa [z4] using c_ qP e.symm))
      rw[z1,z2,if_neg (Ne.symm Yy)];norm_num
 refine ⟨h1,?_⟩
 ext i j;simp only[qU,mul_apply,qn,qg, qb,one_apply];rw[JG j _ fun x x1 x2=>by
  have : vA n x j=0:=by_contra fun h=>(jA x j h).elim
   (fun e=>x1 e.symm) (fun e=>x2 (by rw[← z4 x,e,z4]))
  rw[this,mul_zero]]
 obtain ⟨d1,d2,h3⟩:=kD j;by_cases Yy : i=j
 · subst Yy;rcases h3 with ⟨_,b⟩|⟨_,b⟩<;>rw[d1,b]<;>norm_num
 · by_cases Bc : i=qP j
   · subst Bc;rw[if_neg (kC j)]
     rcases h3 with ⟨a,b⟩|⟨a,b⟩<;>rw[d1,d2,a,b]<;>norm_num
   · have z1 : vA n j i=0:=by_contra fun h=>(jA j i h).elim Yy Bc
     have z2 : vA n (qP j) i=0:=by_contra fun h=>(jA (qP j) i h).elim Bc (by rw[z4];exact Yy)
     rw[z1,z2,if_neg Yy];norm_num
private lemma vi (n : ℕ) :
 qS n = vA n * (1 - v9 n) := by
 simp only[v9,sub_neg_eq_add,mul_add,mul_one,← mul_assoc,(vh n).1,one_mul, vB,add_sub_cancel]
private lemma jB {n : ℕ} (i j : qD n) :
 let b := i.1.1; let w := (qK n j).1.1
 vB n i j =
  if (b.1.2.1 = w.1.2.1 ∧ ((b.1.2.2.1 = 0 ∧ w.1.2.2.1 = 2 ∧ w.1.1.1 = b.1.1.1 + 1) ∨
   (w.1.2.2.1 = 0 ∧ b.1.2.2.1 = 2 ∧ b.1.1.1 = w.1.1.1 + 1))) ∨
   (b.1.1 = w.1.1 ∧ ((b.1.2.2.1 = 1 ∧ w.1.2.2.1 = 3 ∧ w.1.2.1.1 = b.1.2.1.1 + 1) ∨
    (w.1.2.2.1 = 1 ∧ b.1.2.2.1 = 3 ∧ b.1.2.1.1 = w.1.2.1.1 + 1)))
  then 1 else 0 := by
 intro b w;change qF b w - (if b.1.1=w.1.1∧b.1.2.1=w.1.2.1 then qF b w else 0)=_
 by_cases hs : b.1.1=w.1.1∧b.1.2.1=w.1.2.1
 · rw[if_pos hs,sub_self,eq_comm,if_neg]
   have h1:=xw hs.1;have h2:=xw hs.2
   rintro (⟨_,⟨_,_,h⟩ | ⟨_,_,h⟩⟩ | ⟨_,⟨_,_,h⟩ | ⟨_,_,h⟩⟩)<;>omega
 · rw[if_neg hs,sub_zero];dsimp only[qF,qI]
   rw[if_neg (fun h=>hs ⟨h.1,h.2.1⟩)]
   exact if_congr ⟨fun h=>h.resolve_left fun g=>hs ⟨g.1,g.2.1⟩,Or.inr⟩ rfl rfl
private noncomputable def qV {n : ℕ} (bx WZ : ℝ) (v : qD n → ℝ) : ℝ :=
 ∑ i : qD n,(bx ^ i.1.1.1.1.1 * WZ ^ i.1.1.1.2.1.1 * v i) ^ 2
private lemma vk {n : ℕ} (bx WZ : ℝ) (v : qD n → ℝ) : 0 ≤ qV bx WZ v :=
 sum_nonneg fun _ _ => sq_nonneg _
private lemma kY {n : ℕ} (bx WZ : ℝ) (v : qD n → ℝ) :
 qV bx WZ ((qU n).mulVec v) = (1 / 2 : ℝ) * qV bx WZ v := by
 have QC : ∀ i : qD n, ((qU n).mulVec v i)^2+((qU n).mulVec v (qP i))^2 =
  (1/2:ℝ)*(v i^2+v (qP i)^2):=by
  intro i;have JI : ∀ k : qD n, (qU n).mulVec v k =
   (1/2:ℝ)*(vA n k k*v k+vA n (qP k) k*v (qP k)):=by
   intro k;simp only[mulVec,dotProduct,qU,qn,qg, qb]
   rw[← sum_subset (s₁:={k,qP k}) (subset_univ _) fun x _ hx=>by
    simp only[mem_insert,qp,not_or] at hx
    have : vA n x k=0:=by_contra fun h=>(jA x k h).elim
     (fun e=>hx.1 e.symm) (fun e=>hx.2 (by rw[← z4 x,← e]))
    rw[this,mul_zero,zero_mul]]
   rw[sum_pair (kC k).symm];ring
  rw[JI i,JI (qP i),z4];obtain ⟨d1,d2,h3⟩:=kD i
  rcases h3 with ⟨a,b⟩|⟨a,b⟩<;>rw[d1,d2,a,b]<;>ring
 have DW : 2*qV bx WZ ((qU n).mulVec v)=qV bx WZ v:=by
  have yl : ∀ f : qD n → ℝ,∑ i,f (qP i) = ∑ i,f i:=fun f=>sum_comp ⟨qP,qP,z4,z4⟩ f
  have h1 : 2*qV bx WZ ((qU n).mulVec v) =
   ∑ i : qD n,(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1)^2 *
    (((qU n).mulVec v i)^2+((qU n).mulVec v (qP i))^2):=by
   simp_rw [mul_add,qc];have h2:=yl fun i=>(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1 *
    (qU n).mulVec v i)^2
   have h3 : (∑ i : qD n,(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1)^2 *
    ((qU n).mulVec v (qP i))^2) =
    ∑ i : qD n, (bx^(qP i).1.1.1.1.1*WZ^(qP i).1.1.1.2.1.1 *
     (qU n).mulVec v (qP i))^2 :=
    C_ fun i _=>by dsimp[qP];ring
   rw[h3,h2];dsimp only[qV];have : ∀ i : qD n,(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1)^2 *
    ((qU n).mulVec v i)^2 =
    (bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1*(qU n).mulVec v i)^2:=fun _=>by ring
   simp_rw [this];ring
  rw[h1];simp_rw [QC];have VR : ∀ i : qD n,(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1)^2 *
   ((1/2:ℝ)*(v i^2+v (qP i)^2)) =
   (1/2:ℝ)*(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1*v i)^2 +
   (1/2:ℝ)*(bx^(qP i).1.1.1.1.1*WZ^(qP i).1.1.1.2.1.1 *
    v (qP i))^2:=fun i=>by dsimp[qP];ring
  rw[C_ fun i _=>VR i];rw[qc,← mul_sum,← mul_sum,
   yl (fun i=>(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1*v i)^2)]
  dsimp[qV];ring
 linarith
private lemma kE {n : ℕ} {bx WZ : ℝ} (Yz : 0 < bx) (UD : 0 < WZ) (W7 : ℕ) (v : qD n → ℝ)
 (BV : ∀ j : qD n, (j.1.1.1.1.1 + j.1.1.1.2.1.1) % 2 ≠ W7 → v j = 0) :
 (∀ i : qD n, (i.1.1.1.1.1 + i.1.1.1.2.1.1) % 2 = W7 → (v9 n).mulVec v i = 0) ∧
  qV bx WZ ((v9 n).mulVec v) ≤
   ((if W7 = 0 then max WZ WZ⁻¹ else max bx bx⁻¹) ^ 2 / 2) * qV bx WZ v := by
 set u:=(vB n).mulVec v;have JJ : (v9 n).mulVec v = -((qU n).mulVec u):=by
  dsimp only[v9,u];rw[Matrix.neg_mulVec,mulVec_mulVec]
 have Xo : ∀ i : qD n,(∀ j,vB n i j=0) ∨ ∃! j : qD n,vB n i j≠0:=by
  intro i;by_cases UH : ∃ j,vB n i j≠0
  · rcases UH with ⟨WB,hj₀⟩
    refine B_ ⟨WB,hj₀,fun WC hj₁ => ?_⟩
    rw[jB i WB] at hj₀;rw[jB i WC] at hj₁;split_ifs at hj₀ with c0;swap;· exact absurd rfl hj₀
    split_ifs at hj₁ with c1;swap;· exact absurd rfl hj₁
    have yO : ∀ {x y : qB n},x.1.1.1=y.1.1.1 → x.1.2.1.1=y.1.2.1.1 →
        x.1.2.2.1=y.1.2.2.1 → x=y:=fun a b g =>
      s_ (p_ (f_ a) (p_ (f_ b) (f_ g)))
    apply (qK n).injective;apply Subtype.ext;apply s_
    rcases c0 with ⟨h1,⟨a,b,c⟩|⟨a,b,c⟩⟩|⟨h1,⟨a,b,c⟩|⟨a,b,c⟩⟩ <;>
      rcases c1 with ⟨AR,⟨a',b',c'⟩|⟨a',b',c'⟩⟩|⟨AR,⟨a',b',c'⟩|⟨a',b',c'⟩⟩
    all_goals first | (exfalso;omega) |
      exact yO (by have:=xw h1;have:=xw AR;omega)
        (by have:=xw h1;have:=xw AR;omega) (by omega)
  · simp only[not_exists,not_not] at UH;exact A_ UH
 have Xk : ∀ Vz WA j : qD n,vB n Vz j≠0 → vB n WA j≠0 → Vz=WA:=by
  intro Vz WA j h1 h2;rw[jB Vz j] at h1;rw[jB WA j] at h2
  split_ifs at h1 with c1;swap;· exact absurd rfl h1
  split_ifs at h2 with c2;swap;· exact absurd rfl h2
  have yO : ∀ {x y : qB n},x.1.1.1=y.1.1.1 → x.1.2.1.1=y.1.2.1.1 →
   x.1.2.2.1=y.1.2.2.1 → x=y:=fun a b g =>
   s_ (p_ (f_ a) (p_ (f_ b) (f_ g)))
  apply Subtype.ext;apply s_;rcases c1 with ⟨g1,⟨a,b,c⟩|⟨a,b,c⟩⟩|⟨g1,⟨a,b,c⟩|⟨a,b,c⟩⟩ <;>
   rcases c2 with ⟨g1',⟨a',b',c'⟩|⟨a',b',c'⟩⟩|⟨g1',⟨a',b',c'⟩|⟨a',b',c'⟩⟩
  all_goals first | (exfalso;omega) |
   exact yO (by have:=xw g1;have:=xw g1';omega)
    (by have:=xw g1;have:=xw g1';omega) (by omega)
 have QE : ∀ i j : qD n,vB n i j≠0 → vB n i j=1∧((j.1.1.1.1.1+j.1.1.1.2.1.1) % 2=0 →
  i.1.1.1.1.1=j.1.1.1.1.1 ∧
   (i.1.1.1.2.1.1=j.1.1.1.2.1.1+1∨j.1.1.1.2.1.1=i.1.1.1.2.1.1+1)) ∧
  ((j.1.1.1.1.1+j.1.1.1.2.1.1) % 2=1 → i.1.1.1.2.1.1=j.1.1.1.2.1.1 ∧
   (i.1.1.1.1.1=j.1.1.1.1.1+1∨j.1.1.1.1.1=i.1.1.1.1.1+1)):=by
  intro i j Ys;have sp:=jB i j;rw[sp] at Ys ⊢
  split_ifs at Ys ⊢ with c;swap;· exact absurd rfl Ys
  have hwp : (j.1.1.1.1.1+j.1.1.1.2.1.1+(qK n j).1.1.1.2.2.1) % 2=1:=(qK n j).1.2
  have Eo : (qK n j).1.1.1.1.1=j.1.1.1.1.1:=rfl
  have D5 : (qK n j).1.1.1.2.1.1=j.1.1.1.2.1.1:=rfl
  refine ⟨rfl,fun UV=>?_,fun Aa=>?_⟩
  · rcases c with ⟨_,⟨_,b,_⟩|⟨b,_,_⟩⟩|⟨g1,⟨_,_,c⟩|⟨_,_,c⟩⟩
    · omega
    · omega
    · exact ⟨xw g1,B_ (D5▸c)⟩
    · exact ⟨xw g1,A_ (D5▸c)⟩
  · rcases c with ⟨g1,⟨_,_,c⟩|⟨_,_,c⟩⟩|⟨_,⟨_,b,_⟩|⟨b,_,_⟩⟩
    · exact ⟨xw g1,B_ (Eo▸c)⟩
    · exact ⟨xw g1,A_ (Eo▸c)⟩
    · omega
    · omega
 have Jh : ∀ i : qD n,(i.1.1.1.1.1+i.1.1.1.2.1.1) % 2=W7 → u i=0:=by
  intro i BA;refine qh fun j _=>?_
  dsimp only;by_cases Ys : vB n i j=0
  · rw[Ys,zero_mul]
  · obtain ⟨_,r0,r1⟩:=QE i j Ys
    have : (j.1.1.1.1.1+j.1.1.1.2.1.1) % 2≠W7:=by
      intro Up;rw[← Up] at BA;by_cases h0 : (j.1.1.1.1.1+j.1.1.1.2.1.1) % 2=0
      · obtain ⟨_,_ | _⟩:=r0 h0<;>omega
      · obtain ⟨_,_ | _⟩:=r1 (by omega)<;>omega
    rw[BV j this,mul_zero]
 refine ⟨fun i BA=>?_,?_⟩
 · rw[JJ,Pi.neg_apply,neg_eq_zero]
   refine qh fun k _=>?_
   by_cases hk : vA n k i=0
   · simp only[qU,qn,qg,hk,smul_zero,zero_mul]
   · have YV : (k.1.1.1.1.1+k.1.1.1.2.1.1) % 2=W7:=by
       dsimp only[vA] at hk;by_cases hs : k.1.1.1.1=(qK n i).1.1.1.1 ∧
           k.1.1.1.2.1=(qK n i).1.1.1.2.1
       · rw[xw hs.1,xw hs.2];exact BA
       · exact absurd (if_neg hs) hk
     rw[Jh k YV,mul_zero]
 · set Mf:ℝ:=if W7=0 then max WZ WZ⁻¹ else max bx bx⁻¹
   have Ds : 0 ≤ Mf:=by
     dsimp[Mf];split_ifs
     · exact le_trans UD.le (le_max_left _ _)
     · exact le_trans Yz.le (le_max_left _ _)
   have Zr : qV bx WZ ((v9 n).mulVec v)=(1/2:ℝ)*qV bx WZ u:=by
     have : qV bx WZ (-((qU n).mulVec u))=qV bx WZ ((qU n).mulVec u) :=
       C_ fun i _=>by dsimp only[Pi.neg_apply];ring
     rw[JJ,this,kY]
   rw[Zr];obtain ⟨u0,UL⟩ : ∃ f,f=u:=⟨_,rfl⟩;rw[← UL]
   suffices hu_le : qV bx WZ u0 ≤ Mf^2*qV bx WZ v by linarith
   let _ : DecidablePred (fun i : qD n => ∃ j,vB n i j≠0) :=
     fun _=>J_ _
   obtain ⟨Wk,Bq⟩ : ∃ S : Finset (qD n),∀ i,i ∈ S ↔ ∃ j,vB n i j≠0 :=
     ⟨u_ fun i => ∃ j,vB n i j≠0, fun _=>mem_filter.trans (and_iff_right (w_ _))⟩
   have Zo : qV bx WZ u0 = ∑ i ∈ Wk,(bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1*u0 i)^2:=by
     dsimp[qV];refine (sum_subset (subset_univ _) fun i _ At=>?_).symm
     simp only[Bq,not_exists,not_not] at At
     have : u0 i=0:=UL▸qh fun j _=>by dsimp only;rw[At j,zero_mul]
     rw[this,mul_zero,sq];ring
   rw[Zo];obtain ⟨Wf,U4⟩ : ∃ f : (i : qD n) → i ∈ Wk → qD n, ∀ i hi,vB n i (f i hi)≠0 :=
     ⟨fun i hi=>r_ ((Bq i).mp hi), fun i hi=>E_ ((Bq i).mp hi)⟩
   have Uv : ∀ (i : qD n) (hi : i ∈ Wk), (bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1*u0 i)^2 ≤
         Mf^2*(bx^(Wf i hi).1.1.1.1.1*WZ^(Wf i hi).1.1.1.2.1.1*v (Wf i hi))^2:=by
     intro i hi;set j:=Wf i hi;have Ys : vB n i j≠0:=U4 i hi
     obtain ⟨h1,r0,r1⟩:=QE i j Ys;have Fa : u0 i=v j:=by
       rw[UL];dsimp only[u,mulVec,dotProduct];rw[sum_eq_single j (fun k _ CE=>by
         rcases Xo i with Yw|⟨WB,_,UW⟩
         · rw[Yw k,zero_mul]
         · have : vB n i k=0:=by_contra fun hk=>CE ((UW k hk).trans (UW j Ys).symm)
           rw[this,zero_mul]) (fun h=>absurd (w_ j) h),h1,one_mul]
     rw[Fa];by_cases Up : (j.1.1.1.1.1+j.1.1.1.2.1.1) % 2=W7
     · have Y6 : bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1 ≤
           Mf*(bx ^ j.1.1.1.1.1*WZ ^ j.1.1.1.2.1.1):=by
         have F3 : ∀ {b : ℝ} (hb : 0 < b) {a c : ℕ},a=c+1∨c=a+1 →
             b ^ a ≤ max b b⁻¹ * b ^ c:=fun {b} hb {a c} h=>by
           rcases h with rfl|rfl
           · rw[pow_succ,mul_comm (b ^ _)];exact d_
               (le_max_left _ _) (P_ hb.le _)
           · have h1 : 1 ≤ max b b⁻¹ * b:=by
               rw[← inv_mul_cancel₀ hb.ne'];exact d_ (le_max_right _ _) hb.le
             rw[pow_succ,mul_left_comm];exact le_mul_of_one_le_right (P_ hb.le a) h1
         by_cases UC : W7=0
         · obtain ⟨he,hs⟩:=r0 (UC▸Up);dsimp only[Mf];rw[if_pos UC,he,mul_left_comm]
           exact a_ (F3 UD hs) (P_ Yz.le _)
         · obtain ⟨he,hs⟩:=r1 (by omega);dsimp only[Mf];rw[if_neg UC,he,← mul_assoc]
           exact d_ (F3 Yz hs) (P_ UD.le _)
       have AR : (bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1)^2 ≤
           (Mf*(bx ^ j.1.1.1.1.1*WZ ^ j.1.1.1.2.1.1))^2 :=
         K_ (l_ (P_ Yz.le _) (P_ UD.le _)) Y6 2
       have:=d_ AR (sq_nonneg (v j))
       linarith [show (bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1*v j)^2 =
           (bx ^ i.1.1.1.1.1*WZ ^ i.1.1.1.2.1.1)^2*v j^2 by ring,
         show (Mf*(bx ^ j.1.1.1.1.1*WZ ^ j.1.1.1.2.1.1))^2*v j^2 =
           Mf^2*(bx ^ j.1.1.1.1.1*WZ ^ j.1.1.1.2.1.1*v j)^2 by ring]
     · rw[BV j Up,mul_zero,zero_pow (by norm_num)]
       exact l_ (sq_nonneg _) (sq_nonneg _)
   calc ∑ i ∈ Wk,(bx ^ i.1.1.1.1.1 * WZ ^ i.1.1.1.2.1.1 * u0 i) ^ 2
       ≤ ∑ i ∈ Wk.attach, Mf^2*(bx^(Wf i.1 i.2).1.1.1.1.1*WZ^(Wf i.1 i.2).1.1.1.2.1.1 *
             v (Wf i.1 i.2))^2:=by
         rw[← sum_attach Wk];exact L_ fun i _=>Uv i.1 i.2
     _ = Mf ^ 2 * ∑ j ∈ Wk.attach.image (fun i => Wf i.1 i.2),
           (bx ^ j.1.1.1.1.1*WZ ^ j.1.1.1.2.1.1*v j)^2:=by
         clear Uv;rw[mul_sum,sum_image fun a _ b _ (he : Wf a.1 a.2=Wf b.1 b.2) =>
           s_ (Xk a.1 b.1 (Wf a.1 a.2) (U4 a.1 a.2)
             (he.symm▸U4 b.1 b.2))]
     _ ≤ Mf ^ 2 * qV bx WZ v := a_ (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg Mf)
private lemma vl {n : ℕ} {bx WZ : ℝ} (Yz : 0 < bx) (UD : 0 < WZ) (v : qD n → ℝ) :
 qV bx WZ ((vd n 2).mulVec v) ≤ (max bx bx⁻¹ * max WZ WZ⁻¹ / 2) ^ 2 * qV bx WZ v ∧
 qV bx WZ ((v9 n).mulVec v) ≤ (max (max bx bx⁻¹) (max WZ WZ⁻¹)) ^ 2 / 2 * qV bx WZ v := by
 let v0 : qD n → ℝ:=fun i=>if (i.1.1.1.1.1+i.1.1.1.2.1.1) % 2=0 then v i else 0
 let v1 : qD n → ℝ:=fun i=>if (i.1.1.1.1.1+i.1.1.1.2.1.1) % 2=1 then v i else 0
 have Qi : v=v0+v1:=by
  funext i;dsimp only[Pi.add_apply,v0,v1];by_cases h : (i.1.1.1.1.1+i.1.1.1.2.1.1) % 2=0
  · rw[if_pos h,if_neg (by omega),add_zero]
  · rw[if_neg h,if_pos (by omega),zero_add]
 have Xr : ∀ (a b : qD n → ℝ),(∀ i,a i=0∨b i=0) →
  qV bx WZ (a+b)=qV bx WZ a+qV bx WZ b:=fun a b h=>by
  dsimp[qV];rw[← qc];refine C_ fun i _=>?_
  rcases h i with ha|hb<;>simp[*]
 have XL : qV bx WZ v=qV bx WZ v0+qV bx WZ v1:=by
  rw[Qi];exact Xr v0 v1 fun i=>by dsimp[v0,v1];split_ifs<;>first | omega | simp
 obtain ⟨Be,CD⟩:=kE Yz UD 0 v0 fun j hj=>if_neg hj
 obtain ⟨B2,AE⟩:=kE Yz UD 1 v1 fun j hj=>if_neg hj
 obtain ⟨Dp,CU⟩:=kE Yz UD 1 ((v9 n).mulVec v0) fun j hj=>Be j (by omega)
 obtain ⟨DY,Cp⟩:=kE Yz UD 0 ((v9 n).mulVec v1) fun j hj=>B2 j (by omega)
 simp only[↓reduceIte,show ¬(1=0) by omega] at CD AE CU Cp;refine ⟨?_,?_⟩
 · have h2eq : (vd n 2).mulVec v =
       (v9 n).mulVec ((v9 n).mulVec v0)+(v9 n).mulVec ((v9 n).mulVec v1):=by
     rw[Qi,show vd n 2=v9 n*v9 n from by simp[vd], ← mulVec_mulVec,mulVec_add,mulVec_add]
   rw[h2eq,Xr _ _ fun i=>by
     by_cases h : (i.1.1.1.1.1+i.1.1.1.2.1.1) % 2=0
     · exact B_ (DY i h)
     · exact A_ (Dp i (by omega))]
   have c0 : qV bx WZ ((v9 n).mulVec ((v9 n).mulVec v0)) ≤
       (max bx bx⁻¹ * max WZ WZ⁻¹ / 2)^2*qV bx WZ v0 :=
     CU.trans ((a_ CD (by positivity)).trans (H_ (by ring)))
   have c1 : qV bx WZ ((v9 n).mulVec ((v9 n).mulVec v1)) ≤
       (max bx bx⁻¹ * max WZ WZ⁻¹ / 2)^2*qV bx WZ v1 :=
     Cp.trans ((a_ AE (by positivity)).trans (H_ (by ring)))
   rw[XL];linarith
 · have h1eq : (v9 n).mulVec v=(v9 n).mulVec v0+(v9 n).mulVec v1:=by
     rw[Qi,mulVec_add]
   rw[h1eq,Xr _ _ fun i=>by
     by_cases h : (i.1.1.1.1.1+i.1.1.1.2.1.1) % 2=0
     · exact A_ (Be i h)
     · exact B_ (B2 i (by omega)),XL]
   set M:=max (max bx bx⁻¹) (max WZ WZ⁻¹);have m1 : max WZ WZ⁻¹ ^ 2 ≤ M^2 :=
     K_ (le_trans UD.le (le_max_left _ _)) (le_max_right _ _) 2
   have m2 : max bx bx⁻¹ ^ 2 ≤ M^2:=K_ (le_trans Yz.le (le_max_left _ _)) (le_max_left _ _) 2
   have w0:=vk bx WZ v0;have w1:=vk bx WZ v1;nlinarith
private lemma kZ {n : ℕ} {bx WZ : ℝ} (Yz : 0 < bx) (UD : 0 < WZ) (k : ℕ) (v : qD n → ℝ) :
 let ρ := max bx bx⁻¹ * max WZ WZ⁻¹ / 2
 qV bx WZ ((vd n (2 * k)).mulVec v) ≤ ρ ^ (2 * k) * qV bx WZ v ∧
 qV bx WZ ((vd n (2 * k + 1)).mulVec v) ≤
  ρ ^ (2 * k) * ((max (max bx bx⁻¹) (max WZ WZ⁻¹)) ^ 2 / 2) * qV bx WZ v := by
 intro ρ
 have hρ : 0 ≤ ρ:=by
  have : 0 < max bx bx⁻¹:=lt_of_lt_of_le Yz (le_max_left bx bx⁻¹)
  have : 0 < max WZ WZ⁻¹:=lt_of_lt_of_le UD (le_max_left WZ WZ⁻¹)
  dsimp[ρ];positivity
 have Zu : ∀ m:ℕ, qV bx WZ ((vd n (2*m)).mulVec v) ≤ ρ ^ (2*m)*qV bx WZ v:=by
  intro m;induction m with
  | zero=>simp only[mul_zero,vd,one_mulVec,pow_zero,one_mul,le_refl]
  | succ m ih =>
   have hp : vd n (2*(m+1))=vd n 2*vd n (2*m):=by
    rw[← ve];congr 1;omega
   rw[hp,← mulVec_mulVec];refine ((vl Yz UD _).1).trans ?_
   refine (a_ ih (sq_nonneg ρ)).trans (H_ ?_)
   rw[← mul_assoc,← pow_add];congr 2;omega
 refine ⟨Zu k,?_⟩
 rw[vd,← mulVec_mulVec];refine ((vl Yz UD _).2).trans ?_
 refine (a_ (Zu k) (by positivity)).trans (H_ (by ring))
private lemma vm (n : ℕ) (m : ℕ) (i j : qD n) :
 |(vd n m) i j| ≤ (1 / 2 : ℝ) ^ (m / 2) := by
 let ej : qD n → ℝ:=single j 1
 have HJ : qV 1 1 ej=1:=by
  rw[qV,sum_eq_single j (fun k _ h=>by simp only[ej,xb h,
    mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow])
    (fun h=>absurd (w_ j) h)]
  simp only[ej,Pi.single_eq_same,one_pow,mul_one]
 have JN : (vd n m) i j=(vd n m).mulVec ej i:=by
  rw[mulVec_single_one];rfl
 have X0 : ((vd n m) i j)^2 ≤ qV 1 1 ((vd n m).mulVec ej):=by
  rw[JN];dsimp only[qV];refine (H_ (by ring)).trans (single_le_sum
    (f:=fun k : qD n=>((1:ℝ) ^ k.1.1.1.1.1*(1:ℝ) ^ k.1.1.1.2.1.1 *
      (vd n m).mulVec ej k)^2)
    (fun _ _=>sq_nonneg _) (w_ i))
 have AW:=kZ (n:=n) one_pos one_pos (m/2) ej;simp only[inv_one,max_self,HJ,mul_one] at AW
 have KB : ((vd n m) i j)^2≤((1/2:ℝ)^(m/2))^2:=by
  by_cases U9 : m % 2=0
  · set k:=m/2
    have hm : m=2*k:=by omega
    have h0 : ((vd n m) i j)^2≤(1/2:ℝ)^(2*k):=by
      have g:=X0;rw[hm] at g;rw[hm];exact g.trans AW.1
    exact h0.trans_eq (by rw[← pow_mul,mul_comm])
  · set k:=m/2
    have hm : m=2*k+1:=by omega
    calc ((vd n m) i j) ^ 2 ≤ (1 / 2 : ℝ) ^ (2 * k) * (1 ^ 2 / 2):=by
          have g:=X0;rw[hm] at g;rw[hm];exact g.trans AW.2
      _ ≤ (1 / 2 : ℝ) ^ (2 * k) := mul_le_of_le_one_right (P_ (by norm_num) _) (by norm_num)
      _ = ((1 / 2 : ℝ) ^ (m / 2)) ^ 2:=by rw[← pow_mul,mul_comm]
 exact abs_le_of_sq_le_sq KB (P_ (by norm_num) _)
private lemma vn : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m / 2)) := by
 have hg : Summable (fun m:ℕ => (141/100:ℝ)*(100/141:ℝ) ^ m) :=
  (xe (by norm_num) (by norm_num)).mul_left _
 refine of_nonneg_of_le (fun _=>by positivity) (fun m=>?_) hg
 rcases Nat.even_or_odd' m with ⟨k,rfl|rfl⟩
 · rw[Nat.mul_div_right _ (by omega),pow_mul]
   exact (K_ (by norm_num) (by norm_num) k).trans
     (le_mul_of_one_le_left (by positivity) (by norm_num))
 · have hk:=K_ (by norm_num : (0:ℝ)≤1/2)
     (by norm_num : (1/2:ℝ)≤(100/141)^2) k
   rw[show (2*k+1)/2=k by omega,pow_succ,pow_mul];linarith
private lemma kB (n : ℕ) : IsUnit (qS n).det ∧ ∀ i j : qD n,
 Summable (fun m : ℕ => ((vd n m * qU n) i j)) ∧
 Summable (fun m : ℕ => |(vd n m * qU n) i j|) ∧
 (qS n)⁻¹ i j = ∑' m : ℕ, (vd n m * qU n) i j := by
 have Eb : ∀ i j : qD n,Summable (fun m:ℕ => (vd n m) i j):=fun i j =>
  (of_nonneg_of_le (fun _=>N_ _)
   (fun m=>vm n m i j) vn).of_abs
 let R : Matrix (qD n) (qD n) ℝ:=fun i j => ∑' m:ℕ,(vd n m) i j
 have Kh : (1-v9 n)*R=1:=by
  ext i j;rw[Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply]
  have Gp : (v9 n*R) i j = ∑' m:ℕ,(vd n (m+1)) i j:=by
   rw[mul_apply];have hl : ∀ k,v9 n i k*R k j = ∑' m:ℕ,v9 n i k*vd n m k j :=
    fun k=>tsum_mul_left.symm
   rw[C_ fun k _=>hl k, ← Summable.tsum_finsetSum fun k _=>(Eb k j).mul_left (v9 n i k)]
   exact tsum_congr fun m=>by rw[vd,mul_apply]
  have UN:=(Eb i j).sum_add_tsum_nat_add 1;rw[sum_range_one,vd] at UN
  change R i j - (v9 n*R) i j=(1 : Matrix (qD n) (qD n) ℝ) i j;rw[Gp];dsimp only[R];linarith
 have JM : qS n*(R*qU n)=1:=by
  rw[vi,qx,← qx (1-v9 n),Kh, Matrix.one_mul,(vh n).1]
 have Ew : IsUnit (qS n).det :=
  IsUnit.of_mul_eq_one (R*qU n).det (by rw[← det_mul,JM,Matrix.det_one])
 have yl : (qS n)⁻¹ = R*qU n:=by
  have:=c_ ((qS n)⁻¹ * ·) JM
  rw[← qx,nonsing_inv_mul _ Ew,Matrix.one_mul,Matrix.mul_one] at this;exact this.symm
 refine ⟨Ew,fun i j=>?_⟩
 have JO :
  Summable (fun m:ℕ => (∑ k : qD n,|qU n k j|)*(1/2:ℝ)^(m/2)) :=
  vn.mul_left _
 have Qg : Summable (fun m:ℕ => |(vd n m*qU n) i j|) :=
  of_nonneg_of_le (fun _=>N_ _) (fun m=>by
   rw[mul_apply,sum_mul];exact (qr _ _).trans (L_ fun k _=>by
    rw[abs_mul,mul_comm];exact a_ (vm n m i k)
     (N_ _))) JO
 refine ⟨Qg.of_abs,Qg,?_⟩
 rw[yl,mul_apply];have hr : ∀ k,R i k*qU n k j = ∑' m:ℕ,vd n m i k*qU n k j :=
  fun k=>tsum_mul_right.symm
 rw[C_ fun k _=>hr k, ← Summable.tsum_finsetSum fun k _=>(Eb i k).mul_right (qU n k j)]
 exact tsum_congr fun m=>by rw[mul_apply]
private lemma kF {n : ℕ} (hn : 3 ≤ n) (p q : xo n) :
 let up : ℤ := ((qT hn p).1.1.1.1 : ℤ)
 let vp : ℤ := ((qT hn p).1.1.1.2.1 : ℤ)
 let uq : ℤ := ((qJ hn q).1.1.1.1 : ℤ)
 let vq : ℤ := ((qJ hn q).1.1.1.2.1 : ℤ)
 |qC hn p q| ≤ 85 * (25 / 49 : ℝ) ^ max (uq - up).natAbs (vq - vp).natAbs ∧
  |qC hn p q| ≤ 71 * (5 / 7 : ℝ) ^ ((uq - up).natAbs + (vq - vp).natAbs) := by
 intro up vp uq vq;obtain ⟨jp,Qa⟩ : ∃ x,x=(qK n).symm (qT hn p):=⟨_,rfl⟩
 obtain ⟨iq,Q8⟩ : ∃ x,x=qJ hn q:=⟨_,rfl⟩;have XX : ∀ {bx WZ : ℝ} (Yz : 0 < bx) (UD : 0 < WZ),
  let ρ:=max bx bx⁻¹ * max WZ WZ⁻¹ / 2
  ρ < 1 →
  |qC hn p q| ≤
   (1/(1 - ρ))*((141/100:ℝ)⁻¹ + max (max bx bx⁻¹) (max WZ WZ⁻¹)/2) *
    bx^(uq-up)*WZ^(vq-vp):=by
  intro bx WZ Yz UD ρ hρ1
  have hρ0 : 0 ≤ ρ:=by
   have:=lt_of_lt_of_le Yz (le_max_left bx bx⁻¹)
   have:=lt_of_lt_of_le UD (le_max_left WZ WZ⁻¹)
   dsimp[ρ];positivity
  obtain ⟨hs,Qg,Yu⟩:=(kB n).2 jp iq;let v0:=(qU n).mulVec (single iq 1)
  have AS : qV bx WZ v0=(1/2:ℝ)*(bx ^ iq.1.1.1.1.1*WZ ^ iq.1.1.1.2.1.1)^2 :=
   by
   rw[kY];dsimp only[qV];rw[sum_eq_single iq
    (fun k _ hk=>by rw[xb hk,mul_zero,sq,mul_zero])
    (fun h=>absurd (w_ _) h),Pi.single_eq_same,mul_one]
  set M:=max (max bx bx⁻¹) (max WZ WZ⁻¹)
  have DS : 0 < M:=lt_of_lt_of_le (lt_of_lt_of_le Yz (le_max_left bx bx⁻¹)) (le_max_left _ _)
  obtain ⟨sc,Ar⟩ : ∃ x,x=bx^(uq-up)*WZ^(vq-vp):=⟨_,rfl⟩
  have Kv : 0 ≤ sc:=Ar▸l_ (Z_ Yz.le _) (Z_ UD.le _)
  have J9 : bx ^ iq.1.1.1.1.1*WZ ^ iq.1.1.1.2.1.1 =
   (bx ^ jp.1.1.1.1.1*WZ ^ jp.1.1.1.2.1.1)*sc:=by
   have Kq : (jp.1.1.1.1.1:ℤ)=up:=by rw[Qa];rfl
   have KR : (jp.1.1.1.2.1.1:ℤ)=vp:=by rw[Qa];rfl
   have Kc : (iq.1.1.1.1.1:ℤ)=uq:=by rw[Q8]
   have KK : (iq.1.1.1.2.1.1:ℤ)=vq:=by rw[Q8]
   rw[Ar,← qe bx iq.1.1.1.1.1,← qe WZ iq.1.1.1.2.1.1,
    ← qe bx jp.1.1.1.1.1,← qe WZ jp.1.1.1.2.1.1, Kq,KR,Kc,KK]
   have e1 : bx ^ up*bx^(uq-up)=bx ^ uq:=by
    rw[← zpow_add₀ Yz.ne'];exact c_ (bx ^ ·) (by ring)
   have e2 : WZ ^ vp*WZ^(vq-vp)=WZ ^ vq:=by
    rw[← zpow_add₀ UD.ne'];exact c_ (WZ ^ ·) (by ring)
   calc bx ^ uq * WZ ^ vq = (bx ^ up * bx ^ (uq - up)) * (WZ ^ vp * WZ ^ (vq - vp)):=by
         rw[e1,e2]
     _ = (bx ^ up * WZ ^ vp) * (bx ^ (uq - up) * WZ ^ (vq - vp)):=by ring
  have Za : ∀ k:ℕ,
   |(vd n (2*k)*qU n) jp iq| +
    |(vd n (2*k+1)*qU n) jp iq| ≤
    ρ ^ k*((141/100:ℝ)⁻¹ + M/2)*sc:=by
   intro k;obtain ⟨he,ho⟩:=kZ Yz UD k v0;have Uv : ∀ (m:ℕ) {B : ℝ} (hB : 0 ≤ B),
    qV bx WZ ((vd n m).mulVec v0) ≤ B^2*(bx ^ iq.1.1.1.1.1*WZ ^ iq.1.1.1.2.1.1)^2 →
    |(vd n m*qU n) jp iq| ≤ B*sc:=by
    intro m B hB U5;have JN : (vd n m*qU n) jp iq=(vd n m).mulVec v0 jp:=by
     dsimp only[v0];rw[mulVec_mulVec,mulVec_single_one,col_apply]
    have h1 : (bx ^ jp.1.1.1.1.1*WZ ^ jp.1.1.1.2.1.1*(vd n m*qU n) jp iq)^2 ≤
     (bx ^ jp.1.1.1.1.1*WZ ^ jp.1.1.1.2.1.1*(B*sc))^2:=by
     rw[JN];refine (single_le_sum
      (f:=fun x=>(bx ^ x.1.1.1.1.1*WZ ^ x.1.1.1.2.1.1*(vd n m).mulVec v0 x)^2)
      (fun _ _=>sq_nonneg _) (w_ jp)).trans (U5.trans (H_ ?_))
     rw[J9];ring
    have y0 : 0 < bx ^ jp.1.1.1.1.1*WZ ^ jp.1.1.1.2.1.1 :=
     mul_pos (pow_pos Yz _) (pow_pos UD _)
    have Z9:=abs_le_of_sq_le_sq h1 (l_ y0.le (l_ hB Kv));rw[abs_mul,abs_of_pos y0] at Z9
    exact le_of_mul_le_mul_left Z9 y0
   have DS : 0 ≤ M:=le_max_of_le_left (le_max_of_le_left Yz.le)
   have D8 : |(vd n (2*k)*qU n) jp iq| ≤ ρ ^ k*(141/100:ℝ)⁻¹ * sc:=by
    refine Uv (2*k) (l_ (P_ hρ0 k) (by norm_num)) (he.trans ?_)
    have UC : 0 ≤ ρ ^ (2*k):=P_ hρ0 _
    have AW : (ρ ^ k*(141/100:ℝ)⁻¹)^2 = ρ ^ (2*k)*(141/100:ℝ)⁻¹ ^ 2:=by
     rw[mul_pow,← pow_mul,mul_comm k 2]
    rw[AS,AW,← mul_assoc];exact d_ (a_ (by norm_num) UC)
      (sq_nonneg _)
   have ho' : |(vd n (2*k+1)*qU n) jp iq| ≤ ρ ^ k*(M/2)*sc:=by
    refine Uv (2*k+1) (l_ (P_ hρ0 k) (div_nonneg DS (by norm_num)))
      (ho.trans (H_ ?_))
    have AW : (ρ ^ k*(M/2))^2 = ρ ^ (2*k)*(M/2)^2:=by
     rw[mul_pow,← pow_mul,mul_comm k 2]
    rw[AS,AW];ring
   linarith
  have Xf : Summable (fun k:ℕ => ρ ^ k):=xe hρ0 hρ1
  dsimp only[qC];rw[← Qa,← Q8,abs_neg,Yu];have XS : |∑' m:ℕ,(vd n m*qU n) jp iq| ≤
   ∑' m:ℕ,|(vd n m*qU n) jp iq|:=by
   refine le_of_tendsto_of_tendsto
    hs.hasSum.tendsto_sum_nat.abs Qg.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N=>qr _ _)
  refine XS.trans ?_
  rw[mul_assoc,← Ar];refine Qg.tsum_le_of_sum_range_le fun N=>?_
  have wr : range N ⊆ (range N).biUnion fun k => {2*k,2*k+1}:=by
   intro m hm;have:=mem_range.mp hm
   refine mem_biUnion.mpr ⟨m/2,mem_range.mpr (by omega),?_⟩
   simp only[mem_insert,qp];omega
  calc ∑ m ∈ range N,|(vd n m * qU n) jp iq|
      ≤ ∑ k ∈ range N,(|(vd n (2*k)*qU n) jp iq| +
          |(vd n (2*k+1)*qU n) jp iq|):=by
        refine (sum_le_sum_of_subset_of_nonneg wr fun _ _ _=>N_ _).trans ?_
        rw[Finset.sum_biUnion fun a _ b _ h=>disjoint_left.mpr fun x ha hb=>h (by
          simp only[mem_insert,qp] at ha hb;omega)]
        exact L_ fun k _=>by rw[sum_pair (by omega)]
    _ ≤ (∑ k ∈ range N,ρ ^ k) * ((141 / 100 : ℝ)⁻¹ + M / 2) * sc:=by
        rw[sum_mul,sum_mul];exact L_ fun k _=>Za k
    _ ≤ (1 / (1 - ρ)) * ((141 / 100 : ℝ)⁻¹ + M / 2) * sc:=by
        have DS : 0 ≤ M:=le_max_of_le_left (le_max_of_le_left Yz.le)
        refine d_ (mul_le_mul_of_nonneg_right ?_
          (add_nonneg (by norm_num) (div_nonneg DS (by norm_num)))) Kv
        rw[one_div,← xf hρ0 hρ1];exact Xf.sum_le_tsum _ fun _ _=>P_ hρ0 _
 have yA : ∀ (r:ℝ) (hr : 0 < r) (d:ℤ),
  ∃ b:ℝ,0 < b∧max b b⁻¹ = max r r⁻¹ ∧ b ^ d=r ^ d.natAbs:=by
  intro r hr d;by_cases hd : 0 ≤ d
  · refine ⟨r,hr,rfl,?_⟩
    rw[← qe];congr 1;omega
  · refine ⟨r⁻¹,inv_pos.mpr hr,by rw[inv_inv,max_comm],?_⟩
    rw[inv_zpow,← zpow_neg,← qe];congr 1;omega
 refine ⟨?_,?_⟩
 · by_cases UX : (vq-vp).natAbs≤(uq-up).natAbs
   · obtain ⟨bx,Yz,ER,Ed⟩:=yA (25/49) (by norm_num) (uq-up)
     have Cc : max bx bx⁻¹ = 49/25:=by rw[ER];norm_num
     have h:=XX Yz one_pos (by simp only[Cc,inv_one,max_self];norm_num)
     simp only[Cc,inv_one,max_self,Ed,one_zpow,mul_one] at h;clear XX yA;rw[Nat.max_eq_left UX]
     exact h.trans (d_ (by norm_num) (P_ (by norm_num) _))
   · obtain ⟨WZ,UD,Ck,Dr⟩:=yA (25/49) (by norm_num) (vq-vp)
     rw[show max (25/49:ℝ) (25/49)⁻¹ = 49/25 by norm_num] at Ck
     have h:=XX one_pos UD (by simp only[Ck,inv_one,max_self];norm_num)
     simp only[Ck,inv_one,max_self,Dr,one_zpow,one_mul] at h
     clear XX yA;rw[Nat.max_eq_right (by omega)]
     exact h.trans (d_ (by norm_num) (P_ (by norm_num) _))
 · obtain ⟨bx,Yz,ER,Ed⟩:=yA (5/7) (by norm_num) (uq-up)
   obtain ⟨WZ,UD,Ck,Dr⟩:=yA (5/7) (by norm_num) (vq-vp)
   have XA : max bx bx⁻¹ = 7/5:=ER.trans (by norm_num)
   have XC : max WZ WZ⁻¹ = 7/5:=Ck.trans (by norm_num)
   have h:=XX Yz UD (by simp only[XA,XC];norm_num)
   simp only[XA,XC,max_self,Ed,Dr] at h;clear XX yA;rw[pow_add,← mul_assoc];exact h.trans (d_
     (d_ (by norm_num) (P_ (by norm_num) _))
     (P_ (by norm_num) _))
private def xE {n : ℕ} (c : qB n) (hc : qQ c = true) : qB n := have hi:=(q7 c).mp hc
 ⟨(⟨n - c.1.2.1.1,by omega⟩,c.1.1,⟨(c.1.2.2.1+1) % 4,by omega⟩),by dsimp only;omega⟩
private def jC (d : Fin 4) : Fin 4 :=
 if d.1 = 0 then 2 else if d.1 = 1 then 1 else if d.1 = 2 then 0 else 3
private def zF {n : ℕ} (c : qB n) (hc : qQ c = true) : qB n := have hi:=(q7 c).mp hc
 ⟨(⟨n - c.1.1.1,by omega⟩,c.1.2.1,jC c.1.2.2),by
   dsimp[jC];split_ifs<;>omega⟩
private def qY {n : ℕ} (c : qB n) : ℝ := (-1 : ℝ) ^ c.1.2.1.1 * (if c.1.2.2.1 = 3 then -1 else 1)
private lemma jD {n : ℕ} (c : qB n) : qY c * qY c = 1 := by
 dsimp only[qY]
 rcases neg_one_pow_eq_or ℝ c.1.2.1.1 with h|h<;>rw[h]<;>split_ifs<;>norm_num
private lemma vo {n : ℕ} (a b : qB n) (ha : qQ a = true) (hb : qQ b = true) :
 qY a * qY b * qF (xE a ha) (xE b hb) = qF a b := by
 have F7:=(q7 a).mp ha;have GZ:=(q7 b).mp hb;have Bd:=zb _ a.1.2.2.2;have C0:=zb _ b.1.2.2.2
 have CK : ∀ v:ℕ,(-1:ℝ) ^ v*(-1:ℝ)^(v+1) = -1:=fun v=>by
  rw[pow_succ,← mul_assoc,zc];norm_num
 have UU : qY a=(-1:ℝ) ^ a.1.2.1.1*(if a.1.2.2.1=3 then -1 else 1):=rfl
 have Ue : qY b=(-1:ℝ) ^ b.1.2.1.1*(if b.1.2.2.1=3 then -1 else 1):=rfl
 dsimp only[xE,qF,qI];simp only[ext_iff];set ua:=a.1.1.1;set va:=a.1.2.1.1;set da:=a.1.2.2.1
 set ub:=b.1.1.1;set vb:=b.1.2.1.1;set db:=b.1.2.2.1
 have : da<4:=a.1.2.2.2;have : db<4:=b.1.2.2.2
 have Ai : qY a=(-1:ℝ) ^ va*(if da=3 then -1 else 1):=UU
 have Ag : qY b=(-1:ℝ) ^ vb*(if db=3 then -1 else 1):=Ue
 clear UU Ue ha hb;clear_value ua va da ub vb db;have UU:=Ai;have Ue:=Ag;clear Ai Ag
 by_cases hs : ua=ub∧va=vb
 · simp only[hs.1,hs.2,true_and]
   by_cases B9 : (da+1) % 4=db∨(db+1) % 4=da
   · rw[UU,Ue,hs.2];rcases Bd with ga|ga|ga|ga<;>rcases C0 with gb|gb|gb|gb <;>
       (rw[ga,gb] at B9 ⊢;first | omega | (norm_num;first | done | exact zc vb))
   · rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),mul_zero]
 · have hf1 : ∀ P:Prop,¬(ua=ub∧va=vb∧P):=fun _ g=>hs ⟨g.1,g.2.1⟩
   have DZ : ∀ P:Prop,¬(n - va=n - vb∧ua=ub∧P):=fun _ g=>hs ⟨g.2.1,by omega⟩
   simp only[hf1,DZ,↓reduceIte];by_cases hv : va=vb
   · have hnu : ua≠ub:=fun g=>hs ⟨g,hv⟩
     simp only[hv,hnu,true_and,false_and,false_or,or_false];by_cases g1 : da=0∧db=2
     · rw[UU,Ue,hv,g1.1,g1.2];norm_num;split_ifs<;>first | rfl | omega | exact zc vb
     · by_cases g2 : db=0∧da=2
       · rw[UU,Ue,hv,g2.1,g2.2];norm_num;split_ifs<;>first | rfl | omega | exact zc vb
       · rw[if_neg (by omega),if_neg (by omega),mul_zero]
   · have hnv : n - va≠n - vb:=by omega
     simp only[hv,hnv,false_and,false_or,or_false];by_cases hu : ua=ub
     · simp only[hu,true_and]
       by_cases g1 : da=1∧db=3
       · rw[UU,Ue,g1.1,g1.2];norm_num;split_ifs with c1 c2 <;>
           first | rfl | omega | (rw[c2];linarith [CK va])
       · by_cases g2 : db=1∧da=3
         · rw[UU,Ue,g2.1,g2.2];norm_num;split_ifs with c1 c2<;>first | rfl | omega |
               (rw[c2,mul_comm ((-1:ℝ) ^ _) ((-1:ℝ) ^ vb)];linarith [CK vb])
         · rw[if_neg (by omega),if_neg (by omega),mul_zero]
     · simp only[hu,false_and,↓reduceIte,mul_zero]
private lemma vs {n : ℕ} (a b : qB n) (ha : qQ a = true) (hb : qQ b = true) :
 qY a * qY b * qF (zF a ha) (zF b hb) = qF a b := by
 have F7:=(q7 a).mp ha;have GZ:=(q7 b).mp hb;have Bd:=zb _ a.1.2.2.2;have C0:=zb _ b.1.2.2.2
 have CK : ∀ v:ℕ,(-1:ℝ) ^ v*(-1:ℝ)^(v+1) = -1:=fun v=>by
  rw[pow_succ,← mul_assoc,zc];norm_num
 let rd:ℕ → ℕ:=fun d=>if d=0 then 2 else if d=2 then 0 else if d=1 then 1 else 3
 have Gu : ∀ d : Fin 4,(jC d).1=rd d.1:=fun d=>by fin_cases d<;>rfl
 have UU : qY a=(-1:ℝ) ^ a.1.2.1.1*(if a.1.2.2.1=3 then -1 else 1):=rfl
 have Ue : qY b=(-1:ℝ) ^ b.1.2.1.1*(if b.1.2.2.1=3 then -1 else 1):=rfl
 dsimp only[zF,qF,qI];simp only[ext_iff,Gu];set ua:=a.1.1.1;set va:=a.1.2.1.1;set da:=a.1.2.2.1
 set ub:=b.1.1.1;set vb:=b.1.2.1.1;set db:=b.1.2.2.1
 have : da<4:=a.1.2.2.2;have : db<4:=b.1.2.2.2
 have Ai : qY a=(-1:ℝ) ^ va*(if da=3 then -1 else 1):=UU
 have Ag : qY b=(-1:ℝ) ^ vb*(if db=3 then -1 else 1):=Ue
 clear UU Ue ha hb;clear_value ua va da ub vb db;have UU:=Ai;have Ue:=Ag;clear Ai Ag
 by_cases hs : ua=ub∧va=vb
 · simp only[hs.1,hs.2,true_and]
   by_cases B9 : (da+1) % 4=db∨(db+1) % 4=da
   · rw[UU,Ue,hs.2];rcases Bd with ga|ga|ga|ga<;>rcases C0 with gb|gb|gb|gb <;>
       (rw[ga,gb] at B9 ⊢;
        first | omega | (dsimp only[rd];norm_num;first | done | exact zc vb))
   · have hr : ¬((rd da=0∧rd db=3)∨(rd da=3∧rd db=0)) ∧
         ¬((rd da+1) % 4=rd db∨(rd db+1) % 4=rd da):=by
       rcases Bd with ga|ga|ga|ga<;>rcases C0 with gb|gb|gb|gb <;>
         (rw[ga,gb] at B9 ⊢;first | omega | (dsimp only[rd];norm_num))
     rw[if_neg hr.1,if_neg (by have:=hr.2;omega),if_neg (by omega),if_neg (by omega), mul_zero]
 · have hf1 : ∀ P:Prop,¬(ua=ub∧va=vb∧P):=fun _ g=>hs ⟨g.1,g.2.1⟩
   have DZ : ∀ P:Prop,¬(n - ua=n - ub∧va=vb∧P):=fun _ g=>hs ⟨by omega,g.2.1⟩
   simp only[hf1,DZ,↓reduceIte];have Xi : ∀ x,x<4 → (rd x=0 ↔ x=2)∧(rd x=2 ↔ x=0) ∧
       (rd x=1 ↔ x=1)∧(rd x=3 ↔ x=3):=fun x hx=>by
     rcases (zb x (by omega)) with rfl|rfl|rfl|rfl <;>
       (dsimp only[rd];norm_num)
   rcases Xi da (by omega) with ⟨ra0,ra2,ra1,ra3⟩;rcases Xi db (by omega) with ⟨rb0,rb2,rb1,rb3⟩
   clear Xi;by_cases hv : va=vb
   · have hnu : ua≠ub:=fun g=>hs ⟨g,hv⟩
     have VM : n - ua≠n - ub:=by omega
     simp only[hv,hnu,VM,true_and,false_and,false_or,or_false];by_cases g1 : da=0∧db=2
     · rw[UU,Ue,hv,g1.1,g1.2];dsimp only[rd];norm_num
       split_ifs<;>first | rfl | omega | exact zc vb
     · by_cases g2 : db=0∧da=2
       · rw[UU,Ue,hv,g2.1,g2.2];dsimp only[rd];norm_num
         split_ifs<;>first | rfl | omega | exact zc vb
       · simp only[ra0,ra2,rb0,rb2];rw[if_neg (by omega),if_neg (by omega),mul_zero]
   · simp only[hv,false_and,false_or]
     by_cases hu : ua=ub
     · simp only[hu,true_and]
       by_cases g1 : da=1∧db=3
       · rw[UU,Ue,g1.1,g1.2];dsimp only[rd];norm_num;split_ifs with c1 <;>
           first | rfl | omega | (rw[c1];linarith [CK va])
       · by_cases g2 : db=1∧da=3
         · rw[UU,Ue,g2.1,g2.2];dsimp only[rd];norm_num;split_ifs with c1<;>first | rfl | omega |
               (rw[c1,mul_comm ((-1:ℝ) ^ _) ((-1:ℝ) ^ vb)];linarith [CK vb])
         · simp only[ra1,ra3,rb1,rb3]
           split_ifs<;>first | omega | exact mul_zero _
     · have hnu : n - ua≠n - ub:=by omega
       simp only[hu,hnu,false_and,↓reduceIte,mul_zero]
private lemma vt {n : ℕ} (hn : 3 ≤ n) (φ : {x : qB n // qQ x = true} ≃
 {x : qB n // qQ x = true})
 (hg : ∀ a b, qY a.1 * qY b.1 * qF (φ a).1 (φ b).1 = qF a.1 b.1) :
 ((∀ a, Q_ (φ a).1 = Q_ a.1) → ∀ p q p' q' : xo n,
  (φ ⟨(qT hn p).1.1, (qT hn p).2⟩).1 = (qT hn p').1.1 →
  (φ ⟨(qJ hn q).1.1, (qJ hn q).2⟩).1 = (qJ hn q').1.1 → qC hn p' q' =
   qY (qT hn p).1.1 * qY (qJ hn q).1.1 * qC hn p q) ∧
 ((∀ a, Q_ (φ a).1 = 1 - Q_ a.1) → ∀ p q p' q' : xo n,
  (φ ⟨(qT hn p).1.1, (qT hn p).2⟩).1 = (qJ hn q').1.1 →
  (φ ⟨(qJ hn q).1.1, (qJ hn q).2⟩).1 = (qT hn p').1.1 → qC hn p' q' =
   qY (qT hn p).1.1 * qY (qJ hn q).1.1 * qC hn p q) := by
 have hA:=(kB n).1;have mkE : ∀ (WI WK:ℕ),(∀ a,Q_ a.1=WI → Q_ (φ a).1=WK) →
  (∀ a,Q_ a.1=WK → Q_ (φ.symm a).1=WI) →
  ∃ e : {c : {c : qB n // Q_ c=WI} // qQ c.1=true} ≃
   {c : {c : qB n // Q_ c=WK} // qQ c.1=true}, ∀ x,(e x).1.1=(φ ⟨x.1.1,x.2⟩).1 :=
  fun _ _ hp hm=>⟨
   { toFun:=fun x=>⟨⟨(φ ⟨x.1.1,x.2⟩).1,hp _ x.1.2⟩,(φ _).2⟩
     invFun:=fun x=>⟨⟨(φ.symm ⟨x.1.1,x.2⟩).1,hm _ x.1.2⟩,(φ.symm _).2⟩
     left_inv:=fun x=>s_ (s_ (by
       dsimp only;exact c_ qy (φ.symm_apply_apply ⟨x.1.1,x.2⟩)))
     right_inv:=fun x=>s_ (s_ (by
       dsimp only;exact c_ qy (φ.apply_symm_apply ⟨x.1.1,x.2⟩))) },fun _=>rfl⟩
 have yz : ∀ (M : Matrix (qD n) (qD n) ℝ) (p q p' q' : xo n), qS n *
  of (fun j k=>qY (qK n j).1.1*qY k.1.1*M j k)=1 →
  M ((qK n).symm (qT hn p)) (qJ hn q)=(qS n)⁻¹ ((qK n).symm (qT hn p')) (qJ hn q') →
  qC hn p' q' = qY (qT hn p).1.1*qY (qJ hn q).1.1*qC hn p q:=by
  intro M p q p' q' Gr hm;have hi:=c_ ((qS n)⁻¹ * ·) Gr
  rw[← qx,nonsing_inv_mul _ hA,Matrix.one_mul,Matrix.mul_one] at hi
  have he:=congrFun (congrFun hi ((qK n).symm (qT hn p))) (qJ hn q);simp only[of_apply,qf] at he
  set gw:=qY (qT hn p).1.1;set gb:=qY (qJ hn q).1.1;set v:=M ((qK n).symm (qT hn p)) (qJ hn q)
  dsimp only[qC];rw[← hm,← he];have e1 : gw*gw=1:=jD _;have e2 : gb*gb=1:=jD _
  calc -v = -((gw * gw) * (gb * gb) * v):=by rw[e1,e2,one_mul,one_mul]
    _ = gw * gb * -(gw * gb * v):=by ring
 refine ⟨fun yB p q p' q' AW EC=>?_,fun yB p q p' q' AW EC=>?_⟩
 · have hm : ∀ r a,Q_ a.1=r → Q_ (φ.symm a).1=r:=fun r a hr=>by
     have h1:=yB (φ.symm a);rw[φ.apply_symm_apply,hr] at h1;exact h1.symm
   obtain ⟨eB,Et⟩:=mkE 0 0 (fun a h=>(yB a).trans h) (hm 0)
   obtain ⟨eW,FR⟩:=mkE 1 1 (fun a h=>(yB a).trans h) (hm 1)
   let ψ:=(qK n).trans (eW.trans (qK n).symm)
   refine yz (fun j k=>(qS n)⁻¹ (ψ j) (eB k)) p q p' q' (by
     ext i k;simp only[mul_apply,of_apply,qS];have ht : ∀ j,qF i.1.1 (qK n j).1.1 *
         (qY (qK n j).1.1*qY k.1.1*(qS n)⁻¹ (ψ j) (eB k)) =
         qY i.1.1*qY k.1.1*(qF (eB i).1.1 (qK n (ψ j)).1.1*(qS n)⁻¹ (ψ j) (eB k)) :=
       fun j=>by
         rw[← hg ⟨i.1.1,i.2⟩ ⟨(qK n j).1.1,(qK n j).2⟩,Et i,
           show (qK n (ψ j)).1.1=(φ ⟨(qK n j).1.1,(qK n j).2⟩).1 by
             simp only[ψ,trans_apply,qf];exact FR _]
         have U3 : qY (qK n j).1.1*qY (qK n j).1.1=1:=jD _
         set ks:=qF (φ ⟨i.1.1,i.2⟩).1 (φ ⟨(qK n j).1.1,(qK n j).2⟩).1;set a:=(qS n)⁻¹ (ψ j) (eB k)
         calc qY i.1.1 * qY (qK n j).1.1 * ks * (qY (qK n j).1.1 * qY k.1.1 * a)
             = (qY (qK n j).1.1*qY (qK n j).1.1)*(qY i.1.1*qY k.1.1*(ks*a)):=by ring
           _ = qY i.1.1 * qY k.1.1 * (ks * a):=by rw[U3,one_mul]
     rw[C_ fun j _=>ht j,← mul_sum,sum_comp ψ fun m =>
       qF (eB i).1.1 (qK n m).1.1*(qS n)⁻¹ m (eB k)]
     have hs : (∑ m,qF (eB i).1.1 (qK n m).1.1*(qS n)⁻¹ m (eB k)) =
         (qS n*(qS n)⁻¹) (eB i) (eB k):=by
       simp only[mul_apply,qS]
     rw[hs,Matrix.mul_nonsing_inv _ hA];simp only[one_apply,eB.apply_eq_iff_eq];by_cases h : i=k
     · rw[if_pos h,h,mul_one];exact jD _
     · rw[if_neg h,mul_zero]) ?_
   refine congr_arg₂ (fun a b=>(qS n)⁻¹ a b) ?_
     (s_ (s_ ((Et _).trans EC)))
   simp only[ψ,trans_apply,qf];exact c_ ((qK n).symm) (s_ (s_ ((FR _).trans AW)))
 · have hm : ∀ r≤1,∀ a,Q_ a.1=1-r → Q_ (φ.symm a).1=r :=
     fun r _ a hr=>by
       have h1:=yB (φ.symm a);rw[φ.apply_symm_apply,hr] at h1
       have : Q_ (φ.symm a).1<2:=k_ _ (by omega);omega
   obtain ⟨eBW,CO⟩:=mkE 0 1 (fun a h=>by rw[yB,h]) (hm 0 (by omega))
   obtain ⟨eWB,Ci⟩:=mkE 1 0 (fun a h=>by rw[yB,h]) (hm 1 (by omega))
   let ψ:=(qK n).trans eWB
   refine yz (fun j k=>(qS n)⁻¹ ((qK n).symm (eBW k)) (ψ j)) p q p' q' (by
     ext i k;simp only[mul_apply,of_apply,qS];have ht : ∀ j,qF i.1.1 (qK n j).1.1 *
         (qY (qK n j).1.1*qY k.1.1*(qS n)⁻¹ ((qK n).symm (eBW k)) (ψ j)) =
         qY i.1.1*qY k.1.1*((qS n)⁻¹ ((qK n).symm (eBW k)) (ψ j) *
             qF (ψ j).1.1 (eBW i).1.1):=fun j=>by
       rw[← hg ⟨i.1.1,i.2⟩ ⟨(qK n j).1.1,(qK n j).2⟩,jX (ψ j).1.1,
           CO i,show (ψ j).1.1=(φ ⟨(qK n j).1.1,(qK n j).2⟩).1 from Ci _]
       have U3:=jD (qK n j).1.1;set ks:=qF (φ ⟨i.1.1,i.2⟩).1 (φ ⟨(qK n j).1.1,(qK n j).2⟩).1
       set a:=(qS n)⁻¹ ((qK n).symm (eBW k)) (ψ j)
       calc qY i.1.1 * qY (qK n j).1.1 * ks * (qY (qK n j).1.1 * qY k.1.1 * a)
           = (qY (qK n j).1.1*qY (qK n j).1.1)*(qY i.1.1*qY k.1.1*(a*ks)):=by ring
         _ = qY i.1.1 * qY k.1.1 * (a * ks):=by rw[U3,one_mul]
     rw[C_ fun j _=>ht j,← mul_sum,sum_comp ψ fun m =>
       (qS n)⁻¹ ((qK n).symm (eBW k)) m*qF m.1.1 (eBW i).1.1]
     have hs : (∑ m,(qS n)⁻¹ ((qK n).symm (eBW k)) m*qF m.1.1 (eBW i).1.1)=((qS n)⁻¹ * qS n)
           ((qK n).symm (eBW k)) ((qK n).symm (eBW i)):=by
       simp only[mul_apply,qS,qf]
     rw[hs,nonsing_inv_mul _ hA];simp only[one_apply,apply_eq_iff_eq,eBW.apply_eq_iff_eq]
     by_cases h : k=i
     · rw[if_pos h,h,if_pos rfl,mul_one];exact jD _
     · rw[if_neg h,if_neg (Ne.symm h),mul_zero]) ?_
   exact congr_arg₂ (fun a b=>(qS n)⁻¹ a b)
     (c_ ((qK n).symm) (s_ (s_
       (show (eBW (qJ hn q)).1.1=_ from (CO _).trans EC))))
     (s_ (s_ (by
       simp only[ψ,trans_apply,qf];exact (Ci _).trans AW)))
private lemma kG {n : ℕ} (hn : 3 ≤ n) (p q : xo n) :
 let N := 4 * (n - 1);let sk₁ : Fin N := ⟨(2 * p.1 + (n - 1)) % N, k_ _ (by omega)⟩
 let sk₂ : Fin N := ⟨(2 * q.1 + 1 + (n - 1)) % N, k_ _ (by omega)⟩
 let g := qY (qT hn p).1.1 * qY (qJ hn q).1.1
 if n % 2 = 1 then qC hn ⟨sk₁.1 / 2, by omega⟩ ⟨sk₂.1 / 2, by omega⟩ = g * qC hn p q
 else qC hn ⟨sk₂.1 / 2, by omega⟩ ⟨sk₁.1 / 2, by omega⟩ = g * qC hn p q := by
 intro N sk₁ sk₂ g
 have HG : N=4*(n-1):=rfl
 let f : {x : qB n // qQ x=true} → {x : qB n // qQ x=true}:=fun a =>
  ⟨xE a.1 a.2,(q7 _).mpr (by
   have:=(q7 a.1).mp a.2;dsimp only[xE];omega)⟩
 have FF : ∀ a,f (f (f (f a)))=a:=fun a=>by
  have:=(q7 a.1).mp a.2;have:=a.1.2.2.2
  have Dy : ∀ x,(f x).1.1.1.1=n - x.1.1.2.1.1∧(f x).1.1.2.1.1=x.1.1.1.1 ∧
   (f x).1.1.2.2.1=(x.1.1.2.2.1+1) % 4:=fun _=>⟨rfl,rfl,rfl⟩
  exact s_ (s_ (p_ (f_ (by simp only[Dy];omega))
    (p_ (f_ (by simp only[Dy];omega)) (f_ (by simp only[Dy];omega)))))
 obtain ⟨φ,hφ⟩ : ∃ e : {x : qB n // qQ x=true} ≃
  {x : qB n // qQ x=true},∀ a,e a=f a :=
  ⟨⟨f,fun a=>f (f (f a)),FF,FF⟩,fun _=>rfl⟩
 have XV : ∀ k : Fin N, xE (q1 hn k) (xK hn k).2.2.1 =
  q1 hn ⟨(k.1+(n-1)) % N,k_ _ (by omega)⟩:=fun k=>by
  have hk:=k.2;have AU:=h_ k.1 (n-1);have Az:=k_ k.1 (z_ n (by omega))
  set s:=k.1/(n-1);set rm:=k.1 % (n-1);have Un : s=0∨s=1∨s=2∨s=3:=by
   have : s<4:=q_ (by dsimp[N] at hk;linarith);clear_value s;omega
  have Au : (k.1+(n-1)) % N=((s+1) % 4)*(n-1)+rm:=by
   rw[mul_comm] at AU;rcases Un with h|h|h|h<;>rw[h] at AU
   · rw[show k.1+(n-1)=1*(n-1)+rm by omega, o_ (by dsimp only[N];omega),h]
   · rw[show k.1+(n-1)=2*(n-1)+rm by omega, o_ (by dsimp only[N];omega),h]
   · rw[show k.1+(n-1)=3*(n-1)+rm by omega, o_ (by dsimp only[N];omega),h]
   · rw[show k.1+(n-1)=rm+1*N by dsimp only[N];omega,qz,
         o_ (by dsimp only[N];omega),h];norm_num
  have Uh : ((k.1+(n-1)) % N)/(n-1)=(s+1) % 4:=by
   rw[Au,mul_comm,mul_add_div (by omega),div_eq_zero_iff.mpr (B_ Az),add_zero]
  have DC : ((k.1+(n-1)) % N) % (n-1)=rm:=by
   rw[Au,mul_comm,mul_add_mod,o_ Az]
  have K9 : k.1=s*(n-1)+rm:=by
   dsimp only[s,rm];rw[mul_comm];exact (h_ k.1 (n-1)).symm
  have FI : ∀ (j : Fin N) (sj rj:ℕ),rj < n-1 → j.1=sj*(n-1)+rj →
   (sj=0 → (q1 hn j).1.1.1=rj+1∧(q1 hn j).1.2.1.1=1∧(q1 hn j).1.2.2.1=3) ∧
   (sj=1 → (q1 hn j).1.1.1=n - 1∧(q1 hn j).1.2.1.1=rj+1∧(q1 hn j).1.2.2.1=0) ∧
   (sj=2 → (q1 hn j).1.1.1=n-1 - rj∧(q1 hn j).1.2.1.1=n-1 ∧
    (q1 hn j).1.2.2.1=1) ∧
   (sj=3 → (q1 hn j).1.1.1=1∧(q1 hn j).1.2.1.1=n-1-rj ∧
    (q1 hn j).1.2.2.1=2):=fun j sj rj _ BH=>by
   dsimp only[q1,qB];refine ⟨fun g=>?_,fun g=>?_,fun g=>?_,fun g=>?_⟩
   · rw[g] at BH;rw[dif_pos (by omega)];exact ⟨by dsimp;omega,rfl,za⟩
   · rw[g] at BH;rw[dif_neg (by omega),dif_pos (by omega)]
     exact ⟨rfl,by dsimp;omega,rfl⟩
   · rw[g] at BH;rw[dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
     exact ⟨by dsimp;omega,rfl,rfl⟩
   · rw[g] at BH;rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
     exact ⟨rfl,by dsimp;omega,rfl⟩
  have Ax:=FI k s rm Az K9
  have Aw:=FI ⟨(k.1+(n-1)) % N,k_ _ (by omega)⟩ ((s+1) % 4) rm Az Au
  have Yr : ∀ {a b : qB n},
   a.1.1.1=b.1.1.1 → a.1.2.1.1=b.1.2.1.1 → a.1.2.2.1=b.1.2.2.1 → a=b :=
   fun e1 e2 e3=>s_ (p_ (f_ e1) (p_ (f_ e2) (f_ e3)))
  rcases Un with h|h|h|h
  · obtain ⟨a1,a2,a3⟩:=Ax.1 h;obtain ⟨b1,b2,b3⟩:=Aw.2.1 (by omega)
    exact Yr (by dsimp[xE];omega) (by dsimp[xE];omega)
      (by dsimp[xE];omega)
  · obtain ⟨a1,a2,a3⟩:=Ax.2.1 h;obtain ⟨b1,b2,b3⟩:=Aw.2.2.1 (by omega)
    exact Yr (by dsimp[xE];omega) (by dsimp[xE];omega)
      (by dsimp[xE];omega)
  · obtain ⟨a1,a2,a3⟩:=Ax.2.2.1 h;obtain ⟨b1,b2,b3⟩:=Aw.2.2.2 (by omega)
    exact Yr (by dsimp[xE];omega) (by dsimp[xE];omega)
      (by dsimp[xE];omega)
  · obtain ⟨a1,a2,a3⟩:=Ax.2.2.2 h;obtain ⟨b1,b2,b3⟩:=Aw.1 (by omega)
    exact Yr (by dsimp[xE];omega) (by dsimp[xE];omega)
      (by dsimp[xE];omega)
 have QU : 2 ∣ N:=⟨2*(n-1),by dsimp[N];ring⟩
 have hG:=vt hn φ (fun a b=>by simp only[hφ];exact vo a.1 b.1 a.2 b.2)
 split_ifs with UT
 · refine hG.1 (fun a=>?_) p q ⟨sk₁.1/2,by omega⟩ ⟨sk₂.1/2,by omega⟩ ?_ ?_
   · have:=(q7 a.1).mp a.2;have:=a.1.1.2.2.2
     rw[hφ];dsimp only[f,xE,Q_];omega
   · rw[hφ];refine (XV ⟨2*p.1,by omega⟩).trans ?_
     dsimp only[qT];congr 1;apply f_
     have : sk₁.1 % 2=0:=by dsimp[sk₁];rw[mod_mod_of_dvd _ QU];omega
     dsimp[sk₁] at this ⊢;omega
   · rw[hφ];refine (XV ⟨2*q.1+1,by omega⟩).trans ?_
     dsimp only[qJ];congr 1;apply f_
     have : sk₂.1 % 2=1:=by dsimp[sk₂];rw[mod_mod_of_dvd _ QU];omega
     dsimp[sk₂] at this ⊢;omega
 · refine hG.2 (fun a=>?_) p q ⟨sk₂.1/2,by omega⟩ ⟨sk₁.1/2,by omega⟩ ?_ ?_
   · have:=(q7 a.1).mp a.2;have:=a.1.1.2.2.2
     rw[hφ];dsimp only[f,xE,Q_];omega
   · rw[hφ];refine (XV ⟨2*p.1,by omega⟩).trans ?_
     dsimp only[qJ];congr 1;apply f_
     have : sk₁.1 % 2=1:=by dsimp[sk₁];rw[mod_mod_of_dvd _ QU];omega
     dsimp[sk₁] at this ⊢;omega
   · rw[hφ];refine (XV ⟨2*q.1+1,by omega⟩).trans ?_
     dsimp only[qT];congr 1;apply f_
     have : sk₂.1 % 2=0:=by dsimp[sk₂];rw[mod_mod_of_dvd _ QU];omega
     dsimp[sk₂] at this ⊢;omega
private lemma vu {n : ℕ} (hn : 3 ≤ n) (UT : n % 2 = 1)
 (p q : xo n) (hp : 2 * p.1 < n - 1) (hq : 2 * q.1 + 1 < n - 1) :
 qC hn ⟨(n - 2 - (2 * q.1 + 1)) / 2, by omega⟩
   ⟨(n - 2 - 2 * p.1) / 2, by omega⟩ = qC hn p q := by
 let f : {x : qB n // qQ x=true} → {x : qB n // qQ x=true}:=fun a =>
  ⟨zF a.1 a.2,(q7 _).mpr (by
   have:=(q7 a.1).mp a.2;dsimp[zF];omega)⟩
 have DH : Function.LeftInverse f f:=fun a=>by
  have:=(q7 a.1).mp a.2;have:=a.1.1.2.2.2
  refine s_ (s_ (p_ (f_ (by dsimp[f,zF];omega))
    (p_ rfl (f_ (by dsimp[f,zF,jC];split_ifs<;>omega)))))
 obtain ⟨φ,hφ⟩ : ∃ φ : {x : qB n // qQ x=true} ≃
  {x : qB n // qQ x=true},∀ a,(φ a).1=zF a.1 a.2 :=
  ⟨⟨f,f,DH,DH⟩,fun _=>rfl⟩
 have QS : ∀ (k:ℕ) (hk : k < n-1),
  let kf : xn n:=⟨k,by omega⟩
  zF (q1 hn kf) (xK hn kf).2.2.1=q1 hn ⟨n-2-k,by omega⟩ ∧
    qY (q1 hn kf)=1:=fun k hk=>by
  have hc : ∀ (m:ℕ) (hm : m < n-1), (q1 hn ⟨m,by omega⟩).1.1.1=m+1 ∧
      (q1 hn ⟨m,by omega⟩).1.2.1.1=1∧(q1 hn ⟨m,by omega⟩).1.2.2.1=3:=fun m hm=>by
    dsimp only[q1,qB];rw[dif_pos hm];exact ⟨rfl,rfl,rfl⟩
  obtain ⟨u1,v1,d1⟩:=hc k hk;obtain ⟨u2,v2,d2⟩:=hc (n-2-k) (by omega)
  refine ⟨s_ (p_ (f_ (by dsimp only[zF];omega))
    (p_ (f_ (by dsimp only[zF];omega))
      (f_ (by dsimp only[zF,jC];rw[d1,d2];norm_num)))),?_⟩
  dsimp only[qY];rw[d1,v1];norm_num
 have XQ : ∀ d : Fin 4,(jC d).1 % 2=d.1 % 2:=fun d=>by fin_cases d<;>rfl
 have h:=(vt hn φ (fun a b=>by
  simp only[hφ];exact vs a.1 b.1 a.2 b.2)).2
  (fun a=>by
   have:=(q7 a.1).mp a.2;have:=XQ a.1.1.2.2
   rw[hφ];dsimp only[zF,Q_];omega)
  p q ⟨(n-2 - (2*q.1+1))/2,by omega⟩ ⟨(n-2 - 2*p.1)/2,by omega⟩
  (by
   rw[hφ];exact (QS (2*p.1) hp).1.trans
    (c_ (q1 hn) (f_ (by dsimp;omega))))
  (by
   rw[hφ];exact (QS (2*q.1+1) hq).1.trans
    (c_ (q1 hn) (f_ (by dsimp;omega))))
 dsimp only[qT,qJ] at h
 rwa [(QS (2*p.1) hp).2,(QS (2*q.1+1) hq).2,one_mul,one_mul] at h
private lemma vv {n : ℕ} (hn : 2400 ≤ n)
 (p q : xo n) (hp : 2 * p.1 < n - 1) (hq : 2 * q.1 + 1 + 1152 ≤ n - 1) :
 |qC (by omega : 3 ≤ n) p q -
   qC (by omega : 3 ≤ n + 1) ⟨p.1, by omega⟩ ⟨q.1, by omega⟩| ≤
   8 * (1 / 2 : ℝ) ^ 574 := by
 have Yp : 3 ≤ n:=by omega
 have UA : 3 ≤ n+1:=by omega
 let yI : qB n → qB (n+1):=fun c=>⟨(⟨c.1.1.1,by omega⟩,⟨c.1.2.1.1,by omega⟩,c.1.2.2),by
     have:=c.2;dsimp only at this ⊢;omega⟩
 obtain ⟨W2,Yv⟩ : ∃ W2 : qD n → qD (n+1), ∀ x,(W2 x).1.1=yI x.1.1 :=
  ⟨fun x=>⟨⟨yI x.1.1,x.1.2⟩,(q7 _).mpr (by
   have:=(q7 x.1.1).mp x.2;dsimp only[yI];omega)⟩,fun _=>rfl⟩
 have Qe : Injective W2:=fun a b h=>by
  have hc:=(Yv a).symm.trans ((c_ (fun z : qD (n+1)=>z.1.1) h).trans (Yv b))
  exact s_ (s_ (s_ (p_
   (f_ (c_ (fun z : qB (n+1)=>z.1.1.1) hc))
   (p_ (f_ (c_ (fun z : qB (n+1)=>z.1.2.1.1) hc))
    (c_ (fun z : qB (n+1)=>z.1.2.2) hc)))))
 have Zv : ∀ a b : qB n,qI (yI a) (yI b) ↔ qI a b :=
  fun a b=>by dsimp only[qI,yI];simp only[ext_iff]
 have JF : ∀ a b : qB n,qF (yI a) (yI b)=qF a b:=fun a b=>by
  dsimp only[qF];simp only[Zv,yI,ext_iff]
 have Xl : ∀ x : qD n,(qK (n+1) (W2 x)).1.1=yI (qK n x).1.1 :=
  fun x=>s_ (p_ (f_ (by change (W2 x).1.1.1.1.1=_;rw[Yv];rfl))
    (p_ (f_ (by change (W2 x).1.1.1.2.1.1=_;rw[Yv];rfl))
      (by change zE (W2 x).1.1.1.2.2=_;rw[Yv];rfl)))
 have ZD : ∀ x z : qD n,vA (n+1) (W2 x) (W2 z)=vA n x z:=fun x z=>by
  dsimp only[vA];rw[Yv,Xl,JF];simp only[yI,ext_iff]
 have JC : ∀ x z : qD n,vB (n+1) (W2 x) (W2 z)=vB n x z:=fun x z=>by
  rw[jB,jB,Yv,Xl];dsimp only[yI];simp only[ext_iff]
 clear Zv JF Xl;have X5 : ∀ x : qD n,qP (W2 x)=W2 (qP x):=fun x=>s_ (s_ (by
  have h1:=Yv x;have h2:=Yv (qP x)
  exact s_ (p_ (f_ (by change (W2 x).1.1.1.1.1=_;rw[h1,h2];rfl))
    (p_ (f_ (by change (W2 x).1.1.1.2.1.1=_;rw[h1,h2];rfl))
      (f_ (by change ((W2 x).1.1.1.2.2.1+2) % 4=_;rw[h1,h2];rfl))))))
 have yW : ∀ {N : ℕ} (a b : qD N), qU N a b≠0 → a=b∨a=qP b:=fun a b h=>by
  simp only[qU,qn,qg,qb] at h;exact jA b a (qt h)
 have Kn : ∀ x z : qD n,v9 (n+1) (W2 x) (W2 z)=v9 n x z:=fun x z=>by
  simp only[v9,Matrix.neg_apply,mul_apply,neg_inj]
  have h1 : ∀ {N : ℕ} (a b : qD N),∑ k,qU N a k*vB N k b =
   qU N a a*vB N a b+qU N a (qP a)*vB N (qP a) b :=
   fun a b=>by
    rw[← qi _ _ (w_ a), ← qi _ _ (mem_erase.mpr ⟨kC a,w_ _⟩), qh fun k hk=>by
     rcases mem_erase.mp hk with ⟨h2,h1⟩;have : qU _ a k=0:=by_contra fun ED =>
      (yW a k ED).elim (fun e=>(mem_erase.mp h1).1 e.symm)
       (fun e=>h2 (by rw[e,z4]))
     rw[this,zero_mul],add_zero]
  rw[h1,h1,X5];simp only[qU,qn,qg, qb,ZD,JC]
 have XM : ∀ y w : qD (n+1),v9 (n+1) y w≠0 →
  y.1.1.1.1.1 ≤ w.1.1.1.1.1+1∧y.1.1.1.2.1.1 ≤ w.1.1.1.2.1.1+1:=fun y w h=>by
  simp only[v9,Matrix.neg_apply,mul_apply,neg_ne_zero] at h;obtain ⟨k,_,hk⟩:=qs h
  have h1 : k.1.1.1.1.1=y.1.1.1.1.1∧k.1.1.1.2.1.1=y.1.1.1.2.1.1:=by
   rcases yW y k (qw hk) with rfl|rfl<;>exact ⟨rfl,rfl⟩
  have h2:=qt hk;rw[jB] at h2;split_ifs at h2 with hc;swap;· exact absurd rfl h2
  simp only[qK,Equiv.coe_fn_mk,ext_iff] at hc
  rcases hc with ⟨_,⟨_,_,_⟩|⟨_,_,_⟩⟩|⟨_,⟨_,_,_⟩|⟨_,_,_⟩⟩<;>omega
 set jp:=(qK n).symm (qT Yp p);set iq:=qJ Yp q;set YF:=(qK (n+1)).symm (qT UA ⟨p.1,by omega⟩)
 set Wl:=qJ UA ⟨q.1,by omega⟩;have KV : 2*q.1+1 < n - 1:=by omega
 have F2 : iq.1.1.1.1.1=2*q.1+2∧iq.1.1.1.2.1.1=1∧iq.1.1.1.2.2.1=3:=by
  dsimp only[iq,qJ,q1,qB];rw[dif_pos KV];exact ⟨rfl,rfl,rfl⟩
 have Q8 : W2 iq=Wl:=by
  have CH : Wl.1.1.1.1.1=2*q.1+2∧Wl.1.1.1.2.1.1=1∧Wl.1.1.1.2.2.1=3:=by
   dsimp only[Wl,qJ,q1,qB];rw[dif_pos (by omega)];exact ⟨rfl,rfl,rfl⟩
  exact s_ (s_ (by rw[Yv];exact s_ (p_
    (f_ (by dsimp only[yI];omega)) (p_ (f_ (by dsimp only[yI];omega))
      (f_ (by dsimp only[yI];omega))))))
 have Qa : W2 jp=YF:=by
  apply (qK (n+1)).injective;rw[qf];have h1 : (qK (n+1) (W2 jp)).1.1=yI (qT Yp p).1.1:=by
   rw[show (qT Yp p)=qK n jp from (qf _ _).symm]
   exact s_ (p_ (f_ (by change (W2 jp).1.1.1.1.1=_;rw[Yv];rfl))
     (p_ (f_ (by change (W2 jp).1.1.1.2.1.1=_;rw[Yv];rfl))
       (c_ zE (f_ (by rw[Yv])))))
  apply Subtype.ext;apply Subtype.ext;rw[h1];dsimp only[yI,qT,q1,qB]
  rw[dif_pos hp,dif_pos (by omega)]
 have KF : ∀ m≤1148, (∀ y : qD (n+1),(vd (n+1) m*qU (n+1)) y Wl≠0 →
  y.1.1.1.1.1≤2*q.1+2+m∧y.1.1.1.2.1.1≤1+m) ∧
  (∀ x : qD n,(vd n m*qU n) x iq=(vd (n+1) m*qU (n+1)) (W2 x) Wl):=by
  intro m;induction m with
  | zero =>
   intro _;rw[← Q8];simp only[vd,Matrix.one_mul];refine ⟨fun y hy=>?_,fun x=>?_⟩
   · rcases yW y (W2 iq) hy with rfl|rfl
     · rw[Yv];dsimp only[yI];omega
     · dsimp only[qP];rw[Yv];dsimp only[yI];omega
   · simp only[qU,qn,qg,ZD]
  | succ m ih =>
   intro hm;obtain ⟨Yb,Yo⟩:=ih (by omega);have JV : ∀ {N : ℕ},vd N (m+1)*qU N =
       v9 N*(vd N m*qU N):=by
     intro N;rw[vd,qx]
   simp only[JV];refine ⟨fun y hy=>?_,fun x=>?_⟩
   · rw[mul_apply] at hy
     obtain ⟨w,_,hw⟩:=qs hy;have s1:=XM y w (qw hw);have s2:=Yb w (qt hw);omega
   · rw[mul_apply,mul_apply, ← sum_subset (s₁:=univ.image W2) (subset_univ _),
         sum_image fun a _ b _ h=>Qe h]
     · exact C_ fun z _=>by rw[Kn,Yo]
     · intro w _ Bz;by_contra Um
       obtain ⟨wu,wv⟩:=Yb w (qt Um);have Uz:=(q7 w.1.1).mp w.2
       let z : qD n:=⟨⟨⟨(⟨w.1.1.1.1.1,by omega⟩,⟨w.1.1.1.2.1.1,by omega⟩,
         w.1.1.1.2.2),by dsimp only;omega⟩,w.1.2⟩,(q7 _).mpr (by dsimp;omega)⟩
       exact Bz (mem_image.mpr ⟨z,w_ _, s_ (s_ (by rw[Yv];exact s_ rfl))⟩)
 clear ZD JC X5 Kn XM Qe;have Xq : ∀ {N : ℕ} (m:ℕ) (a b : qD N),
  |(vd N m*qU N) a b| ≤ (1/2:ℝ)^(m/2):=fun m a b=>by
  rw[mul_apply,← qi _ _ (w_ b), ← qi _ _ (mem_erase.mpr ⟨kC b,w_ _⟩), qh fun k hk=>by
   rcases mem_erase.mp hk with ⟨h2,h1⟩;have : qU _ k b=0:=by_contra fun ED =>
    (yW k b ED).elim (mem_erase.mp h1).1 h2
   rw[this,mul_zero],add_zero]
  have Bl : |qU _ b b| = 1/2:=by
   simp only[qU,qn,qg,qb, (kD b).1];norm_num
  have E0 : |qU _ (qP b) b| = 1/2:=by
   simp only[qU,qn,qg,qb];rcases (kD b).2.2 with ⟨h,_⟩|⟨h,_⟩<;>(rw[h];norm_num)
  refine (abs_add_le _ _).trans ?_
  rw[abs_mul,abs_mul,Bl,E0];linarith [vm _ m a b,vm _ m a (qP b)]
 have QG : ∀ {N : ℕ} (a b : qD N),
  ∑' k:ℕ,|(vd N (k+1148)*qU N) a b| ≤ 4*(1/2:ℝ)^574 :=
  fun {N} a b=>by
  have B2:=((kB N).2 a b).2.1.comp_injective
   (add_left_injective 1148)
  have JO : Summable (fun k:ℕ => (1/2:ℝ)^574*(1/2:ℝ)^(k/2)):=vn.mul_left _
  refine (tsum_le_tsum (fun k=>(Xq (k+1148) a b).trans (H_ ?_))
   B2 JO).trans ?_
  · rw[show (k+1148)/2=574+k/2 by omega,pow_add]
  · rw[tsum_mul_left,mul_comm (4:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (P_ (by norm_num) _)
    have he:=tsum_even_add_odd (f:=fun m:ℕ => ((1/2:ℝ)^(m/2)))
      ((xe (by norm_num) (by norm_num)).congr fun j =>
        (c_ ((1/2:ℝ) ^ ·) (show 2*j/2=j by omega)).symm)
      ((xe (by norm_num) (by norm_num)).congr fun j =>
        (c_ ((1/2:ℝ) ^ ·) (show (2*j+1)/2=j by omega)).symm)
    rw[← he];simp_rw [show ∀ j,2*j/2=j by omega,show ∀ j,(2*j+1)/2=j by omega]
    rw[xf (by norm_num) (by norm_num)];norm_num
 obtain ⟨hs,Cx,Yu⟩:=(kB n).2 jp iq;obtain ⟨Eu,De,Dh⟩:=(kB (n+1)).2 YF Wl
 change |-((qS n)⁻¹ jp iq) - -((qS (n+1))⁻¹ YF Wl)| ≤ _;rw[Yu,Dh,← hs.sum_add_tsum_nat_add 1148,
  ← Eu.sum_add_tsum_nat_add 1148, C_ fun m hm=>by
   exact ((KF m (by have:=mem_range.mp hm;omega)).2 jp).trans (by rw[Qa])]
 have wr : -((∑ i ∈ range 1148,(vd (n+1) i*qU (n+1)) YF Wl) +
  ∑' k,(vd n (k+1148)*qU n) jp iq) -
  -((∑ i ∈ range 1148,(vd (n+1) i*qU (n+1)) YF Wl) +
  ∑' k,(vd (n+1) (k+1148)*qU (n+1)) YF Wl) =
  (∑' k,(vd (n+1) (k+1148)*qU (n+1)) YF Wl) -
  (∑' k,(vd n (k+1148)*qU n) jp iq):=by ring
 have Xc : ∀ f:ℕ → ℝ,Summable f → Summable (fun k => |f k|) →
  |∑' k,f k| ≤ ∑' k,|f k|:=fun f hf ha=>abs_le.mpr
  ⟨by have:=tsum_le_tsum (fun k=>neg_abs_le (f k)) ha.neg hf;rwa [tsum_neg] at this,
   tsum_le_tsum (fun k=>le_abs_self (f k)) hf ha⟩
 have h1:=Xc _ (Eu.comp_injective (add_left_injective 1148))
  (De.comp_injective (add_left_injective 1148))
 have h2:=Xc _ (hs.comp_injective (add_left_injective 1148))
  (Cx.comp_injective (add_left_injective 1148))
 have t1:=QG YF Wl;have t2:=QG jp iq;rw[wr]
 exact (abs_sub _ _).trans ((add_le_add (h1.trans t1) (h2.trans t2)).trans
  (H_ (by rw[← add_mul];norm_num)))
private noncomputable def xX (du : ℤ) (v : ℕ) : ℕ → List ((ℤ × ℕ × ℕ) × ℝ)
 | 0 => [((du + 1, v, 3), -1 / 2), ((du - 1, v, 1), -1 / 2)]
 | 2 => [((du + 1, v, 3), 1 / 2), ((du - 1, v, 1), -1 / 2)]
 | 1 => ((du, v + 1, 2), -1 / 2) :: (if 2 ≤ v then [((du, v - 1, 0), 1 / 2)] else [])
 | _ => ((du, v + 1, 2), -1 / 2) :: (if 2 ≤ v then [((du, v - 1, 0), -1 / 2)] else [])
private noncomputable def zC (du : ℤ) (v : ℕ) : ℕ → List ((ℤ × ℕ × ℕ) × ℝ)
 | 3 => [((du - 1, v, 0), -1 / 2), ((du - 1, v, 2), 1 / 2)]
 | 1 => [((du + 1, v, 0), -1 / 2), ((du + 1, v, 2), -1 / 2)]
 | 2 => if 2 ≤ v then [((du, v - 1, 1), -1 / 2), ((du, v - 1, 3), -1 / 2)] else []
 | _ => [((du, v + 1, 1), 1 / 2), ((du, v + 1, 3), -1 / 2)]
private def vw (x : (ℤ × ℕ × ℕ) × ℝ) : List ((ℤ × ℕ × ℕ) × ℝ) → List ((ℤ × ℕ × ℕ) × ℝ)
 | [] => [x]
 | y :: ys => if x.1 = y.1 then (y.1, x.2 + y.2) :: ys else y :: vw x ys
private def xG (st : ℤ → ℕ → ℕ → List ((ℤ × ℕ × ℕ) × ℝ))
 (L : List ((ℤ × ℕ × ℕ) × ℝ)) : List ((ℤ × ℕ × ℕ) × ℝ) :=
 L.foldr (fun e YA => (st e.1.1 e.1.2.1 e.1.2.2).foldr (fun f a => vw (f.1,e.2 * f.2) a) YA) []
private def vx {n : ℕ} (u0 : ℤ) (L : List ((ℤ × ℕ × ℕ) × ℝ)) (i : qD n) : ℝ := (L.map fun e =>
 if (i.1.1.1.1.1:ℤ)=u0+e.1.1∧i.1.1.1.2.1.1=e.1.2.1∧i.1.1.1.2.2.1=e.1.2.2 then e.2
 else 0).sum
private def jS (k : ℤ × ℕ × ℕ) : List ((ℤ × ℕ × ℕ) × ℝ) → ℝ
 | [] => 0
 | y :: ys => (if k = y.1 then y.2 else 0) + jS k ys
private def vy (A B : List ((ℤ × ℕ × ℕ) × ℝ)) (s : ℤ) : ℝ :=
 (A.map fun e => e.2 * jS (e.1.1 - s,e.1.2.1,e.1.2.2) B).sum
private def vz (L : List ((ℤ × ℕ × ℕ) × ℝ)) (b : ℕ) (W7 : ℕ) : Prop :=
 ∀ e ∈ L,e.1.1.natAbs ≤ b ∧ 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ b + 1 ∧ e.1.2.2 < 4 ∧
  (e.1.1 + (e.1.2.1 : ℤ) + (e.1.2.2 : ℤ)) % 2 = (W7 : ℤ) % 2
private lemma wA {n : ℕ} (a j : qD n) : v9 n a j =
 let ua := a.1.1.1.1.1; let va := a.1.1.1.2.1.1; let da := a.1.1.1.2.2.1
 let uj := j.1.1.1.1.1; let vj := j.1.1.1.2.1.1; let dj := j.1.1.1.2.2.1
 if da = 0 then (if uj = ua + 1 ∧ vj = va ∧ dj = 3 then -1 / 2 else 0) +
  (if ua = uj + 1 ∧ vj = va ∧ dj = 1 then -1 / 2 else 0)
 else if da = 2 then (if uj = ua + 1 ∧ vj = va ∧ dj = 3 then 1 / 2 else 0) +
  (if ua = uj + 1 ∧ vj = va ∧ dj = 1 then -1 / 2 else 0)
 else if da = 1 then (if uj = ua ∧ vj = va + 1 ∧ dj = 2 then -1 / 2 else 0) +
  (if uj = ua ∧ va = vj + 1 ∧ dj = 0 then 1 / 2 else 0)
 else (if uj = ua ∧ vj = va + 1 ∧ dj = 2 then -1 / 2 else 0) +
  (if uj = ua ∧ va = vj + 1 ∧ dj = 0 then -1 / 2 else 0) := by
 have Xe : ∀ a j : qD n, v9 n a j = -(1/2:ℝ)*(vA n a a*vB n a j +
  vA n (qP a) a*vB n (qP a) j):=fun a j=>by
  simp only[v9,Matrix.neg_apply,mul_apply,qU,qn, qg,qb]
  have wr : ∀ k : qD n,k≠a → k≠qP a → vA n k a=0:=fun k h1 h2=>by
   by_contra Um
   rcases jA k a Um with rfl|he
   · exact h1 rfl
   · exact h2 (by rw[he,z4])
  rw[← qi _ _ (w_ a), ← qi _ _ (mem_erase.mpr ⟨kC a,w_ _⟩), qh fun k hk=>by
   rcases mem_erase.mp hk with ⟨GI,G5⟩;rw[wr k (mem_erase.mp G5).1 GI,mul_zero,zero_mul]]
  ring
 have Qz : ∀ a : qD n,vA n a a=1 ∧
  vA n (qP a) a=(if a.1.1.1.2.2.1=0∨a.1.1.1.2.2.1=3 then 1 else -1):=by
  intro a;refine ⟨(kD a).1,?_⟩
  have hd:=zb _ a.1.1.1.2.2.2;simp only[vA,qP,qK,Equiv.coe_fn_mk,qF,qI, true_and,↓reduceIte,kl]
  rcases hd with h|h|h|h<;>(rw[h];norm_num)
 have XB : ∀ k j : qD n,vB n k j =
  if (k.1.1.1.2.2.1=0∧j.1.1.1.1.1=k.1.1.1.1.1+1∧j.1.1.1.2.1.1=k.1.1.1.2.1.1 ∧
   j.1.1.1.2.2.1=3) ∨
   (k.1.1.1.2.2.1=2∧k.1.1.1.1.1=j.1.1.1.1.1+1∧j.1.1.1.2.1.1=k.1.1.1.2.1.1 ∧
    j.1.1.1.2.2.1=1) ∨
   (k.1.1.1.2.2.1=1∧j.1.1.1.1.1=k.1.1.1.1.1∧j.1.1.1.2.1.1=k.1.1.1.2.1.1+1 ∧
    j.1.1.1.2.2.1=2) ∨
   (k.1.1.1.2.2.1=3∧j.1.1.1.1.1=k.1.1.1.1.1∧k.1.1.1.2.1.1=j.1.1.1.2.1.1+1 ∧
    j.1.1.1.2.2.1=0) then 1 else 0:=fun k j=>by
  have GP:=zb _ k.1.1.1.2.2.2;have Gz:=zb _ j.1.1.1.2.2.2;rw[jB k j]
  dsimp only[qK,Equiv.coe_fn_mk];simp only[ext_iff,kl];refine if_congr ?_ rfl rfl
  rcases GP with gk|gk|gk|gk<;>rcases Gz with gj|gj|gj|gj <;>
   (rw[gk,gj];norm_num;first | done | omega)
 dsimp only;rw[Xe a j,(Qz a).1,(Qz a).2,XB a j,XB (qP a) j];have Bd:=zb _ a.1.1.1.2.2.2
 dsimp only[qP];rcases Bd with h|h|h|h<;>(
  simp only[h];norm_num;split_ifs<;>norm_num)
private lemma wB {n : ℕ} (u0 : ℤ) (FL : 12 ≤ u0) (FT : u0 + 12 ≤ (n : ℤ))
 (b W7 : ℕ) (hb : b ≤ 6) (L : List ((ℤ × ℕ × ℕ) × ℝ)) (hL : vz L b W7) :
 ((u0 % 2 = 1 → W7 = 1 → (v9 n).vecMul (vx u0 L) = vx u0 (xG xX L)) ∧ vz (xG xX L) (b + 1) W7) ∧
 ((u0 % 2 = 0 → W7 = 0 → (v9 n).mulVec (vx u0 L) = vx u0 (xG zC L)) ∧
  vz (xG zC L) (b + 1) W7) := by
 have ye : ∀ x M,vx (n:=n) u0 (vw x M) =
  fun i=>vx u0 [x] i+vx u0 M i:=by
  intro x M;induction M with
  | nil=>funext i;dsimp only[vw,vx,List.map,qj,sum_nil];exact (add_zero _).symm
  | cons y ys ih =>
   funext i;dsimp only[vw];split_ifs with UX
   · rcases x with ⟨kx,wx⟩;rcases y with ⟨ky,wy⟩;dsimp only at UX;subst UX
     simp only[vx,ql,qm,qj,sum_nil,add_zero];split_ifs<;>ring
   · have B4:=congrFun ih i
     simp only[vx,ql,qm,qj,sum_nil, add_zero] at B4 ⊢
     linarith
 have yu : ∀ {x M b' p'},vz [x] b' p' → vz M b' p' → vz (vw x M) b' p':=by
  intro x M b' p' hx hM;induction M with
  | nil=>exact hx
  | cons y ys ih =>
   intro e he;dsimp only[vw] at he;split_ifs at he with UX
   · rcases List.mem_cons.mp he with rfl|h
     · exact hM y mem_cons_self
     · exact hM e (mem_cons_of_mem _ h)
   · rcases List.mem_cons.mp he with rfl|h
     · exact hM e mem_cons_self
     · exact ih (fun z hz=>hM z (mem_cons_of_mem _ hz)) e h
 obtain ⟨Yr,AD⟩ : ∃ f : ∀ (du:ℤ) (v d:ℕ),du.natAbs≤7 → 1 ≤ v → v≤8 → d<4 →
  (u0+du+(v:ℤ)+(d:ℤ)) % 2=0 → qD n,
  ∀ du v d h1 h2 h3 h4 h5,(f du v d h1 h2 h3 h4 h5).1.1.1.1.1=(u0+du).toNat ∧
   (f du v d h1 h2 h3 h4 h5).1.1.1.2.1.1=v∧(f du v d h1 h2 h3 h4 h5).1.1.1.2.2.1=d :=
  ⟨fun du v d _ _ _ hd _ =>
   have : ((u0+du).toNat:ℤ)=u0+du:=toNat_of_nonneg (by omega)
   ⟨⟨⟨(⟨(u0+du).toNat,by omega⟩,⟨v,by omega⟩,⟨d,hd⟩),by dsimp only;omega⟩,
     by dsimp only[Q_];omega⟩,(q7 _).mpr (by dsimp;omega)⟩,
   fun _ _ _ _ _ _ _ _=>⟨rfl,rfl,rfl⟩⟩
 have XI : ∀ (du:ℤ) (v d:ℕ) (As : du.natAbs≤7) (UY : 1 ≤ v) (Uq : v≤8)
  (hd : d<4) (yB : (u0+du+(v:ℤ)+(d:ℤ)) % 2=0) (w:ℝ),
  vx (n:=n) u0 [((du,v,d),w)]=w • single (Yr du v d As UY Uq hd yB) (1:ℝ):=by
  intro du v d As UY Uq hd yB w;funext i
  obtain ⟨mu,mv,md⟩:=AD du v d As UY Uq hd yB;simp only[vx,ql,qm,qj,sum_nil,add_zero,
   Pi.smul_apply,single_apply,qb,mul_ite,mul_one,mul_zero]
  have UW : ((u0+du).toNat:ℤ)=u0+du:=toNat_of_nonneg (by omega)
  have yE : ((i.1.1.1.1.1:ℤ)=u0+du∧i.1.1.1.2.1.1=v∧i.1.1.1.2.2.1=d) ↔
   i=Yr du v d As UY Uq hd yB :=
   ⟨fun ⟨h1,h2,h3⟩ => s_ (s_ (s_ (p_
    (f_ (by rw[mu];omega))
    (p_ (f_ (h2.trans mv.symm)) (f_ (h3.trans md.symm)))))),
    fun he=>by subst he;rw[mu,mv,md];exact ⟨UW,rfl,rfl⟩⟩
  simp only[yE]
 have yo:=@wA n;have QD : ∀ (xs YA : List ((ℤ × ℕ × ℕ) × ℝ)) (w:ℝ),
  vx (n:=n) u0 (xs.foldr (fun f a=>vw (f.1,w*f.2) a) YA) =
   fun i=>w*vx u0 xs i+vx u0 YA i:=by
  intro xs YA w;induction xs with
  | nil=>funext i;simp only[foldr,vx,qm,sum_nil,mul_zero,zero_add]
  | cons f fs ih =>
   funext i;dsimp only[foldr];rw[congrFun (ye _ _) i,congrFun ih i]
   simp only[vx,ql,qm,qj,sum_nil,add_zero];split_ifs<;>ring
 have yc : ∀ {xs YA b' p'} (w:ℝ),vz xs b' p' → vz YA b' p' →
  vz (xs.foldr (fun f a=>vw (f.1,w*f.2) a) YA) b' p':=by
  intro xs YA b' p' w FY E7;induction xs with
  | nil=>exact E7
  | cons f fs ih =>
   dsimp only[foldr];exact yu (fun e he=>by
    rcases List.mem_singleton.mp he with rfl;exact FY f mem_cons_self)
    (ih (fun z hz=>FY z (mem_cons_of_mem _ hz)))
 have XE : ∀ {e},e ∈ L → vz (xX e.1.1 e.1.2.1 e.1.2.2) (b+1) W7:=by
  intro ⟨⟨du,v,d⟩,w⟩ he f hf
  have D8:=hL _ he;dsimp only at D8 ⊢
  obtain ⟨h1,h2,h3,h4,h5⟩:=D8;have DP:=zb d (by omega)
  rcases DP with rfl|rfl|rfl|rfl<;>dsimp only[xX] at hf <;>
   by_cases hv : 2 ≤ v<;>simp only[hv,↓reduceIte,List.mem_cons,not_mem_nil,or_false] at hf <;>
   (rcases hf with rfl|rfl<;>dsimp<;>omega)
 have XO : ∀ {e},e ∈ L → vz (zC e.1.1 e.1.2.1 e.1.2.2) (b+1) W7:=by
  intro ⟨⟨du,v,d⟩,_⟩ he f hf
  obtain ⟨h1,h2,h3,h4,h5⟩:=hL _ he;dsimp only at h1 h2 h3 h4 h5 ⊢
  rcases zb d (by omega) with rfl|rfl|rfl|rfl<;>dsimp only[zC] at hf <;>
    by_cases hv : 2 ≤ v<;>simp only[hv,↓reduceIte,List.mem_cons,not_mem_nil,or_false] at hf <;>
    (rcases hf with rfl|rfl<;>dsimp<;>omega)
 have Ae : ∀ {P Q : Prop} [Decidable P] [Decidable Q] (a:ℝ),(P ↔ Q) →
  (if P then a else 0)=(if Q then a else 0):=fun _ h=>if_congr h rfl rfl
 have Q2 : ∀ (du:ℤ) (v d:ℕ) (As : du.natAbs≤6) (UY : 1 ≤ v) (Uq : v≤7)
  (hd : d<4) (yB : (u0+du+(v:ℤ)+(d:ℤ)) % 2=0) (j : qD n),
  v9 n (Yr du v d (by omega) UY (by omega) hd yB) j=vx u0 (xX du v d) j:=by
  intro du v d As UY Uq hd yB j;rw[yo];have D5 : 1 ≤ j.1.1.1.2.1.1:=((q7 j.1.1).mp j.2).2.2.1
  have UW : ((u0+du).toNat:ℤ)=u0+du:=toNat_of_nonneg (by omega)
  obtain ⟨mu,mv,md⟩:=AD du v d (by omega) UY (by omega) hd yB;dsimp only;rw[mu,mv,md]
  rcases (zb d (by omega)) with rfl|rfl|rfl|rfl<;>simp only[xX,vx,↓reduceIte,ql,qm,qj,
      sum_nil,add_zero]
  · exact congrArg₂ (· + ·) (Ae _ (by omega)) (Ae _ (by omega))
  · by_cases hv : 2 ≤ v<;>simp only[hv,↓reduceIte,ql,qm, qj,sum_nil,add_zero]
    · exact congrArg₂ (· + ·) (Ae _ (by omega)) (Ae _ (by omega))
    · rw[if_neg (show ¬(j.1.1.1.1.1=(u0+du).toNat∧v=j.1.1.1.2.1.1+1 ∧
        j.1.1.1.2.2.1=0) by omega),add_zero];exact Ae _ (by omega)
  · exact congrArg₂ (· + ·) (Ae _ (by omega)) (Ae _ (by omega))
  · by_cases hv : 2 ≤ v<;>simp only[hv,show ¬(3=0) by omega,show ¬(3=2) by omega,
      show ¬(3=1) by omega,↓reduceIte,ql,qm,qj, sum_nil,add_zero]
    · exact congrArg₂ (· + ·) (Ae _ (by omega)) (Ae _ (by omega))
    · rw[if_neg (show ¬(j.1.1.1.1.1=(u0+du).toNat∧v=j.1.1.1.2.1.1+1 ∧
        j.1.1.1.2.2.1=0) by omega),add_zero];exact Ae _ (by omega)
 have Qc : ∀ (du:ℤ) (v d:ℕ) (As : du.natAbs≤6) (UY : 1 ≤ v) (Uq : v≤7)
  (hd : d<4) (yB : (u0+du+(v:ℤ)+(d:ℤ)) % 2=0) (i : qD n),
  v9 n i (Yr du v d (by omega) UY (by omega) hd yB)=vx u0 (zC du v d) i:=by
  intro du v d As UY Uq hd yB i;rw[yo];have hiv : 1 ≤ i.1.1.1.2.1.1:=((q7 i.1.1).mp i.2).2.2.1
  have hid:=i.1.1.1.2.2.2;have UW : ((u0+du).toNat:ℤ)=u0+du:=toNat_of_nonneg (by omega)
  obtain ⟨GA,Cb,GB⟩:=AD du v d (by omega) UY (by omega) hd yB;dsimp only;rw[GA,Cb,GB]
  have Kf : i.1.1.1.2.2.1=0∨i.1.1.1.2.2.1=1∨i.1.1.1.2.2.1=2 ∨
   i.1.1.1.2.2.1=3:=by omega
  by_cases UR : d=2
  · subst UR;by_cases hv : 2 ≤ v<;>rcases Kf with g|g|g|g<;>(
      simp only[g,hv,↓reduceIte,zC,vx,ql,qm,qj, sum_nil]
      first | (norm_num;done) | (norm_num;exact if_congr (by omega) (by norm_num) rfl) |
        (norm_num;intro _ _;omega))
  · rcases (by omega : d=0∨d=1∨d=3) with rfl|rfl|rfl <;>
      rcases Kf with g|g|g|g<;>(
      simp only[g,zC,vx,ql,qm,qj,sum_nil]
      first | (norm_num;done) | (norm_num;exact if_congr (by omega) (by norm_num) rfl))
 clear yo Ae AD;induction L with
 | nil =>
  exact ⟨⟨fun _ _=>funext fun _=>by
   simp only[vx,xG,foldr,qm,sum_nil, vecMul,dotProduct,zero_mul,sum_const_zero],
   fun _ h=>by cases h⟩,
   ⟨fun _ _=>funext fun _=>by
    simp only[vx,xG,foldr,qm,sum_nil, mulVec,dotProduct,mul_zero,sum_const_zero],
    fun _ h=>by cases h⟩⟩
 | cons e es ih =>
  have Fm : vz es b W7:=fun z hz=>hL z (mem_cons_of_mem _ hz)
  have UV:=hL e mem_cons_self;obtain ⟨⟨Yi,YI⟩,⟨Yn,YJ⟩⟩:=ih Fm
   (fun h=>XE (mem_cons_of_mem _ h))
   (fun h=>XO (mem_cons_of_mem _ h))
  have JA : vx (n:=n) u0 (e :: es)=vx u0 [e]+vx u0 es:=funext fun _=>by
   simp only[vx,ql,qm,qj,sum_nil,Pi.add_apply, add_zero]
  refine ⟨⟨fun UL hp=>?_, yc e.2 (XE mem_cons_self) YI⟩, ⟨fun UL hp=>?_,
   yc e.2 (XO mem_cons_self) YJ⟩⟩
  · rw[JA,Matrix.add_vecMul,Yi UL hp]
    rcases e with ⟨⟨du,v,d⟩,w⟩;dsimp only at UV;have o1 : du.natAbs≤7:=by omega
    have o2 : v≤8:=by omega
    have o3 : (u0+du+(v:ℤ)+(d:ℤ)) % 2=0:=by omega
    rw[XI du v d o1 UV.2.1 o2 UV.2.2.2.1 o3 w]
    funext j;dsimp only[xG,foldr] at *;clear ye yu yc YI YJ Qc
    have vr : (v9 n).vecMul (single (Yr du v d o1 UV.2.1 o2 UV.2.2.2.1 o3) 1) j =
        v9 n (Yr du v d o1 UV.2.1 o2 UV.2.2.2.1 o3) j:=by
      simp[vecMul,dotProduct,single_apply]
    rw[congrFun (QD _ _ _) j,Pi.add_apply,Matrix.smul_vecMul,Pi.smul_apply,
        qb,vr,Q2 du v d (by omega) UV.2.1 (by omega) UV.2.2.2.1 o3 j]
  · rw[JA,mulVec_add,Yn UL hp]
    rcases e with ⟨⟨du,v,d⟩,w⟩;dsimp only at UV;have o1 : du.natAbs≤7:=by omega
    have o2 : v≤8:=by omega
    have o3 : (u0+du+(v:ℤ)+(d:ℤ)) % 2=0:=by omega
    rw[XI du v d o1 UV.2.1 o2 UV.2.2.2.1 o3 w]
    funext i;dsimp only[xG,foldr] at *;clear ye yu yc YI YJ Q2
    rw[congrFun (QD _ _ _) i,Pi.add_apply,Matrix.mulVec_smul,Pi.smul_apply,
        qb,mulVec_single_one,col_apply, Qc du v d (by omega) UV.2.1 (by omega) UV.2.2.2.1 o3 i]
private lemma wC {n : ℕ} (u0 u1 : ℤ) (FL : 12 ≤ u0) (FT : u0 + 12 ≤ (n : ℤ))
 (UL : u0 % 2 = 1) (b : ℕ) (hb : b ≤ 6) (A B : List ((ℤ × ℕ × ℕ) × ℝ)) (hA : vz A b 1) :
 dotProduct (vx (n := n) u0 A) (vx (n := n) u1 B) = vy A B (u1 - u0) := by
 have Fk : ∀ (du:ℤ) (v d:ℕ) (i : qD n),
  (i.1.1.1.1.1:ℤ)=u0+du → i.1.1.1.2.1.1=v → i.1.1.1.2.2.1=d →
  vx u1 B i=jS (du - (u1-u0),v,d) B:=by
  intro du v d i h1 h2 h3;induction B with
  | nil=>simp[vx,jS]
  | cons y ys ih =>
   dsimp only[vx,jS,ql,qj];change _+vx u1 ys i=_;rw[ih,h1,h2,h3]
   rcases y with ⟨⟨du',v',d'⟩,wy⟩;refine c_ (· + jS (du - (u1-u0),v,d) ys) ?_
   simp only[Prod.mk.injEq];split_ifs<;>first | rfl | omega
 induction A with
 | nil=>simp[vx,vy,dotProduct]
 | cons e es ih =>
  have he:=hA e mem_cons_self;rcases e with ⟨⟨du,v,d⟩,w⟩;dsimp only at he
  let un:ℕ:=(u0+du).toNat
  have UW : (un:ℤ)=u0+du:=toNat_of_nonneg (by omega)
  let c : qB n:=⟨(⟨un,by omega⟩,⟨v,by omega⟩,⟨d,he.2.2.2.1⟩),by dsimp only;omega⟩
  let Vy : qD n:=⟨⟨c,by dsimp only[Q_,c];omega⟩, (q7 c).mpr (by dsimp only[c];omega)⟩
  have yF : vx (n:=n) u0 (((du,v,d),w) :: es)=w • single Vy (1:ℝ)+vx u0 es:=by
   funext i;dsimp only[vx,ql,qj,Pi.add_apply,Pi.smul_apply]
   rw[single_apply,qb,mul_ite,mul_one,mul_zero]
   refine c_ (· + vx u0 es i) (if_congr ?_ rfl rfl)
   exact ⟨fun ⟨a,b,g⟩ => s_ (s_ (s_ (p_
    (f_ (Int.ofNat.inj (a.trans UW.symm))) (p_ (f_ b) (f_ g))))),
    fun h=>by subst h;exact ⟨UW,rfl,rfl⟩⟩
  rw[yF,add_dotProduct,smul_dotProduct,single_dotProduct,one_mul,qb,
   ih (fun z hz=>hA z (mem_cons_of_mem _ hz)), Fk du v d Vy UW rfl rfl]
  simp[vy]
private lemma wD :
 let zL : ℕ → List ((ℤ × ℕ × ℕ) × ℝ) := fun k => Nat.rec [((0, 1, 2), 1)] (fun _ => xG xX) k
 let zR : ℕ → List ((ℤ × ℕ × ℕ) × ℝ) := fun k =>
  Nat.rec [((0, 1, 3), 1 / 2), ((0, 1, 1), -1 / 2)] (fun _ => xG zC) k
 zL 2 = [((1, 2, 2), -1 / 4), ((-1, 2, 2), 1 / 4)] ∧
 zR 2 = [((-1, 2, 3), 1 / 8), ((-1, 2, 1), -1 / 8), ((1, 2, 3), -1 / 8), ((1, 2, 1), 1 / 8)] ∧
 ∀ s : ℤ, s = -5 ∨ s = -3 ∨ s = -1 ∨ s = 1 ∨ s = 3 ∨ s = 5 →
 vy (zL 1) (zR 0) s = (if s = -1 ∨ s = 1 then 1 / 4 else 0) ∧ vy (zL 3) (zR 2) s =
  (if s = -1 ∨ s = 1 then 1 / 64 else if s = -3 ∨ s = 3 then -1 / 64 else 0) ∧
 vy (zL 5) (zR 4) s =
  (if s = -3 ∨ s = 3 then -1 / 512 else if s = -5 ∨ s = 5 then 1 / 512 else 0) := by
 intro zL zR;have l1 : zL 1 = [((-1,1,1),-1/2),((1,1,3),1/2)]:=by
  change xG xX [((0,1,2),1)]=_;dsimp only[xG,xX,foldr,vw];norm_num [vw]
 have l2 : zL 2 = [((1,2,2),-1/4),((-1,2,2),1/4)]:=by
  change xG xX (zL 1)=_;rw[l1];dsimp only[xG,xX,foldr,vw];norm_num [vw]
 have l3 : zL 3 = [((-2,2,1),-1/8),((0,2,3),1/8),((0,2,1),1/8), ((2,2,3),-1/8)]:=by
  change xG xX (zL 2)=_;rw[l2];dsimp only[xG,xX,foldr,vw];norm_num [vw]
 have l4 : zL 4 = [((2,1,0),1/16),((2,3,2),1/16),((0,1,0),0),((0,3,2),-1/8),
  ((-2,1,0),-1/16),((-2,3,2),1/16)]:=by
  change xG xX (zL 3)=_;rw[l3];dsimp only[xG,xX,foldr,vw];norm_num [vw]
 have l5 : zL 5 = [((-3,3,1),-1/32),((-1,3,3),1/32),((-3,1,1),1/32),((-1,1,3),1/32),
  ((-1,3,1),1/16),((1,3,3),-1/16),((-1,1,1),0),((1,1,3),0),
  ((1,3,1),-1/32),((3,3,3),1/32),((1,1,1),-1/32),((3,1,3),-1/32)]:=by
  change xG xX (zL 4)=_;rw[l4];dsimp only[xG,xX,foldr,vw];norm_num [vw]
 have r1 : zR 1 = [((1,1,2),1/4),((1,1,0),1/4),((-1,1,2),1/4), ((-1,1,0),-1/4)]:=by
  change xG zC [((0,1,3),1/2),((0,1,1),-1/2)]=_;dsimp only[xG,zC,foldr,vw];norm_num [vw]
 have r2 : zR 2 = [((-1,2,3),1/8),((-1,2,1),-1/8),((1,2,3),-1/8), ((1,2,1),1/8)]:=by
  change xG zC (zR 1)=_;rw[r1];dsimp only[xG,zC,foldr,vw];norm_num [vw]
 have r3 : zR 3 = [((2,2,2),-1/16),((2,2,0),-1/16),((0,2,2),0),((0,2,0),1/8),
  ((-2,2,2),1/16),((-2,2,0),-1/16)]:=by
  change xG zC (zR 2)=_;rw[r2];dsimp only[xG,zC,foldr,vw];norm_num [vw]
 have r4 : zR 4 = [((-2,3,3),1/32),((-2,3,1),-1/32),((-2,1,3),-1/32),((-2,1,1),-1/32),
  ((0,3,3),-1/16),((0,3,1),1/16),((0,1,3),0),((0,1,1),0),
  ((2,3,3),1/32),((2,3,1),-1/32),((2,1,3),1/32),((2,1,1),1/32)]:=by
  change xG zC (zR 3)=_;rw[r3];dsimp only[xG,zC,foldr,vw];norm_num [vw]
 refine ⟨l2,r2,fun s hs=>?_⟩
 rw[l1,show zR 0 = [((0,1,3),1/2),((0,1,1),-1/2)] from rfl,l3,r2,l5,r4]
 clear l1 l2 l3 l4 l5 r1 r2 r3 r4;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl<;>(
  dsimp only[vy,jS,List.map,qj,sum_nil];norm_num)
private lemma wE {r : ℕ} (sW : xu r) (Kp : Fin r → ℝ) (tm : ℕ → Fin r → ℝ) (u0 : ℤ) (wl : Fin r → ℤ)
 (ho : ∀ q : Fin r, (wl q - u0) % 2 = 1)
 (yR : ∀ WM WN : Fin r, wl WM = wl WN → WM = WN)
 (BZ : ∀ t : ℕ, 1 ≤ t → ∀ S : xu r, S ⊆ sW → ∀ c : Fin r → ℝ,
  (∑ q ∈ S, c q * |tm t q|) ^ 2 ≤ (1 / 8 : ℝ) * (1 / 16 : ℝ) ^ t * ∑ q ∈ S, c q ^ 2)
 (yF : ∀ A : xu r, A ⊆ sW → ∀ g : ℤ → ℝ, (∀ z, 0 ≤ g z) → ∀ B : ℕ → ℝ, Summable B →
  (∀ k : ℕ, ∑ q ∈ A.filter (fun q => (wl q - u0).natAbs ≤ 2 * (k + 3) + 1),
   g (wl q - u0) * |tm (k + 3) q| ≤ B k) →
  ∑ q ∈ A, |Kp q| * g (wl q - u0) ≤
   (∑ q ∈ A, (|tm 0 q| + |tm 1 q| + |tm 2 q|) * g (wl q - u0)) + ∑' k : ℕ, B k)
 (h15s : ∀ A : xu r, A ⊆ sW → ∀ g : ℤ → ℝ, (∀ z, 0 ≤ g z) →
  ∑ q ∈ A, (|tm 0 q| + |tm 1 q| + |tm 2 q|) * g (wl q - u0) ≤
   (17 / 64 : ℝ) * ((if ∃ q ∈ A, wl q - u0 = -1 then g (-1) else 0) +
    (if ∃ q ∈ A, wl q - u0 = 1 then g 1 else 0)) +
   (9 / 512 : ℝ) * ((if ∃ q ∈ A, wl q - u0 = -3 then g (-3) else 0) +
    (if ∃ q ∈ A, wl q - u0 = 3 then g 3 else 0)) +
   (1 / 512 : ℝ) * ((if ∃ q ∈ A, wl q - u0 = -5 then g (-5) else 0) +
    (if ∃ q ∈ A, wl q - u0 = 5 then g 5 else 0)))
 (W1 : ℤ) (Yt : W1 = 1 ∨ W1 = -1) :
 ∑ q ∈ sW, |Kp q| * (69 / 50 : ℝ) ^ (W1 * (wl q - u0)) ≤ 7415 / 10000 := by
 let α : ℝ:=69/50
 have hα : 0 < α:=by dsimp[α];norm_num
 let g:ℤ → ℝ:=fun z => α ^ (W1*z)
 have hg : ∀ z,0 ≤ g z:=fun _=>Z_ hα.le _
 let B:ℕ → ℝ:=fun k=>(163/282:ℝ)*(4761/10000:ℝ)^(k+3)
 have Bv : B=fun k=>((163/282:ℝ)*(4761/10000:ℝ)^3) *
  (4761/10000:ℝ) ^ k:=funext fun k=>by dsimp only[B];rw[pow_add];ring
 have Ca : Summable B:=Bv▸(xe (by norm_num) (by norm_num)).mul_left _
 refine (yF sW (Finset.Subset.refl _) g hg B Ca fun k=>?_).trans ?_
 · set t:=k+3
   set Sk:=sW.filter fun q=>(wl q-u0).natAbs≤2*t+1
   refine le_of_sq_le_sq ((BZ t (by omega) Sk (filter_subset _ _)
     (fun q=>g (wl q-u0))).trans ?_) (by dsimp[B];positivity)
   let fI : Fin r → ℕ × Bool:=fun q =>
     (((wl q-u0).natAbs-1)/2,if 0 < W1*(wl q-u0) then true else false)
   have KZ : ∀ q ∈ Sk,g (wl q-u0)^2=(if (fI q).2 then α ^ (2*(2*(fI q).1+1):ℤ)
        else α ^ (-(2*(2*(fI q).1+1):ℤ))):=fun q _=>by
     have:=ho q;dsimp only[g,fI];rw[sq,← zpow_add₀ hα.ne',← two_mul]
     by_cases y0 : 0 < W1*(wl q-u0)
     · simp only[y0,↓reduceIte];congr 1;rcases Yt with rfl|rfl<;>omega
     · simp only[y0,↓reduceIte];congr 1;rcases Yt with rfl|rfl<;>omega
   have Du : ∑ q ∈ Sk,g (wl q-u0)^2 ≤ ∑ jb ∈ range (t+1) ×ˢ (univ : Finset Bool),
         (if jb.2 then α ^ (2*(2*jb.1+1):ℤ)
          else α ^ (-(2*(2*jb.1+1):ℤ))):=by
     rw[C_ KZ,← sum_image (f:=fun jb:ℕ × Bool =>
       if jb.2 then α ^ (2*(2*jb.1+1):ℤ) else α ^ (-(2*(2*jb.1+1):ℤ)))
       (g:=fI) fun WM _ WN _ he=>by
       have o1:=ho WM;have o2:=ho WN;have e1:=c_ fst he;have e2:=c_ snd he;dsimp only[fI] at e1 e2
       by_cases p1 : 0 < W1*(wl WM-u0) <;>
         by_cases p2 : 0 < W1*(wl WN-u0)<;>(
         simp only[p1,p2,↓reduceIte] at e1 e2
         first | exact Bool.noConfusion e2 |
           (rcases Yt with rfl|rfl<;>exact yR WM WN (by omega)))]
     refine sum_le_sum_of_subset_of_nonneg (fun jb Fs=>?_)
       fun _ _ _=>by split_ifs<;>exact Z_ hα.le _
     rcases i_ Fs with ⟨q,hq,rfl⟩;exact mem_product.mpr ⟨mem_range.mpr
       (by dsimp only[fI];have:=(m_ hq).2;omega),w_ _⟩
   have Xf : ∑ jb ∈ range (t+1) ×ˢ (univ : Finset Bool),
         (if jb.2 then α ^ (2*(2*jb.1+1):ℤ)
          else α ^ (-(2*(2*jb.1+1):ℤ))) ≤
       (α ^ 2/(α ^ 4-1))*(α ^ 4)^(t+1):=by
     rw[sum_product];simp only[Fintype.sum_bool,↓reduceIte,qa, qc]
     have Jd : ∑ j ∈ range (t+1),α ^ (2*(2*j+1):ℤ) =
         α ^ 2*(((α ^ 4)^(t+1)-1)/(α ^ 4-1)):=by
       have : ∀ j:ℕ,α ^ (2*(2*(j:ℤ)+1):ℤ) = α ^ 2*(α ^ 4) ^ j:=fun j=>by
         rw[← qe α 2,← qe (α ^ 4) j,← qe α 4,← zpow_mul, ← zpow_add₀ hα.ne'];congr 1;push_cast;ring
       simp_rw [this,← mul_sum,geom_sum_eq (by dsimp[α];norm_num : α ^ 4≠1)]
     have Jc : ∑ j ∈ range (t+1),α ^ (-(2*(2*j+1):ℤ)) =
         α ^ (-2:ℤ)*(((α ^ (-4:ℤ))^(t+1)-1)/(α ^ (-4:ℤ)-1)):=by
       have : ∀ j:ℕ,α ^ (-(2*(2*(j:ℤ)+1):ℤ)) = α ^ (-2:ℤ)*(α ^ (-4:ℤ)) ^ j:=fun j =>
         by
         rw[← qe (α ^ (-4:ℤ)) j,← zpow_mul,← zpow_add₀ hα.ne'];congr 1;ring
       simp_rw [this,← mul_sum, geom_sum_eq (by dsimp[α];norm_num : α ^ (-4:ℤ)≠1)]
     rw[Jd,Jc];have A3 : 0≤(α ^ (-4:ℤ))^(t+1):=by positivity
     dsimp only[α] at A3 ⊢
     generalize ((69 / 50 : ℝ) ^ 4) ^ (t + 1) = P
     generalize ((69 / 50 : ℝ) ^ (-4 : ℤ)) ^ (t + 1) = Q at A3 ⊢;norm_num;linarith
   refine (a_ (Du.trans Xf) (by positivity)).trans ?_
   dsimp only[B,α];rw[mul_pow,pow_succ ((69/50:ℝ)^4),
     show (1/8:ℝ)*(1/16) ^ t*((69/50)^2/((69/50)^4-1) *
       (((69/50)^4) ^ t*(69/50)^4)) =
       ((1/8)*(69/50)^6/((69/50)^4-1)) *
       ((1/16:ℝ) ^ t*((69/50)^4) ^ t) by ring,
     ← mul_pow,← pow_mul,show (k+3)*2=2*t by omega,pow_mul]
   refine mul_le_mul (by norm_num) (H_ (by congr 1;norm_num)) (by positivity)
     (by norm_num)
 · have h1:=h15s sW (Finset.Subset.refl _) g hg
   have EJ : ∑' k:ℕ,B k =
       (163/282:ℝ)*(4761/10000:ℝ)^3*(1 - 4761/10000:ℝ)⁻¹:=by
     simp_rw [show ∀ k,B k=((163/282:ℝ)*(4761/10000:ℝ)^3) *
       (4761/10000:ℝ) ^ k from fun k=>by dsimp[B];rw[pow_add];ring]
     rw[tsum_mul_left,xf (by norm_num) (by norm_num)]
   have QH : ∀ d:ℤ,(if ∃ q ∈ sW,wl q - u0=d then g d else 0) ≤ g d :=
     fun d=>by split_ifs<;>[exact le_refl _;exact hg d]
   have DQ : (17/64:ℝ)*(g (-1)+g 1)+(9/512:ℝ)*(g (-3)+g 3) +
       (1/512:ℝ)*(g (-5)+g 5) + ∑' k:ℕ,B k≤7415/10000:=by
     rw[EJ];dsimp only[g,α];rcases Yt with rfl|rfl<;>norm_num
   linarith [QH (-1),QH 1,QH (-3),QH 3,QH (-5),QH 5]
private lemma wG {r : ℕ} (sW : xu r) (Kp : Fin r → ℝ)
 (tm : ℕ → Fin r → ℝ) (u0 : ℤ) (UL : u0 % 2 = 1)
 (Zg : ∀ q ∈ sW, let s := (2 * (q.1 : ℤ) + 2) - u0
  tm 0 q = (if s = -1 ∨ s = 1 then 1 / 4 else 0) ∧
  tm 1 q = (if s = -1 ∨ s = 1 then 1 / 64 else if s = -3 ∨ s = 3 then -1 / 64 else 0) ∧
  tm 2 q = (if s = -3 ∨ s = 3 then -1 / 512 else if s = -5 ∨ s = 5 then 1 / 512 else 0))
 (XT : ∀ q ∈ sW, Summable (fun k : ℕ => |tm (k + 3) q|) ∧
  Kp q = -(tm 0 q + tm 1 q + tm 2 q + ∑' k : ℕ, tm (k + 3) q))
 (BZ : ∀ t : ℕ, 1 ≤ t → ∀ S : xu r, S ⊆ sW → ∀ c : Fin r → ℝ,
  (∑ q ∈ S, c q * |tm t q|) ^ 2 ≤ (1 / 8 : ℝ) * (1 / 16 : ℝ) ^ t * ∑ q ∈ S, c q ^ 2)
 (EA : ∀ t : ℕ, 1 ≤ t → ∀ q ∈ sW, ((2 * (q.1 : ℤ) + 2) - u0).natAbs = 1 →
  |tm t q| ^ 2 ≤ (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ t)
 (JZ : ∀ t q, q ∈ sW → tm t q ≠ 0 → ((2 * (q.1 : ℤ) + 2) - u0).natAbs ≤ 2 * t + 1) :
 let wl : Fin r → ℤ := fun q => 2 * (q.1 : ℤ) + 2
 (∀ q ∈ sW, (wl q - u0).natAbs = 1 → (25 / 96 : ℝ) ≤ -Kp q ∧ |Kp q| ≤ 13 / 48) ∧
 (∀ W1 : ℤ, (W1 = 1 ∨ W1 = -1) →
  ∑ q ∈ sW, |Kp q| * (69 / 50 : ℝ) ^ (W1 * (wl q - u0)) ≤ 7415 / 10000) ∧
 (∑ q ∈ sW.filter (fun q => wl q < u0), |Kp q| ≤ 3160 / 10000) ∧
 (∑ q ∈ sW.filter (fun q => u0 < wl q), |Kp q| ≤ 3160 / 10000) ∧
 (∑ q ∈ sW.filter (fun q => wl q + 1 < u0), |Kp q| ≤ 470 / 10000) ∧
 (∑ q ∈ sW.filter (fun q => u0 + 1 < wl q), |Kp q| ≤ 470 / 10000) := by
 intro wl;have KP : ∀ f:ℕ → ℝ,Summable (fun k => |f k|) → |∑' k,f k| ≤ ∑' k,|f k| :=
  fun _ h=>le_of_tendsto_of_tendsto h.of_abs.hasSum.tendsto_sum_nat.abs
   h.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun _=>qr _ _)
 have ho : ∀ q : Fin r,(wl q-u0) % 2=1:=fun q=>by dsimp only[wl];omega
 have yD : ∀ q ∈ sW,(wl q-u0).natAbs=1 →
  (25/96:ℝ) ≤ -Kp q ∧ |Kp q| ≤ 13/48:=fun q hq h1=>by
  obtain ⟨BC,Xg⟩:=XT q hq;obtain ⟨e1,e5,e9⟩:=Zg q hq
  have Av : wl q-u0 = -1∨wl q - u0=1:=by omega
  have J5 : ∀ k:ℕ,|tm (k+3) q| ≤ (1/256:ℝ)*(1/4:ℝ) ^ k:=fun k =>
   le_of_sq_le_sq ((EA (k+3) (by omega) q hq h1).trans (H_ (by
     rw[pow_add,mul_pow,← pow_mul,mul_comm k 2,pow_mul,
       show (1/4:ℝ)^2=1/16 by norm_num];ring))) (by positivity)
  have QG : ∑' k:ℕ,|tm (k+3) q| ≤ 1/192:=by
   refine (tsum_le_tsum J5 BC
    ((xe (by norm_num) (by norm_num)).mul_left _)).trans ?_
   rw[tsum_mul_left,xf (by norm_num) (by norm_num)];norm_num
  have ZS : |∑' k:ℕ,tm (k+3) q| ≤ 1/192:=(KP _ BC).trans QG
  have v0 : tm 0 q=1/4:=by rw[e1,if_pos Av]
  have v1 : tm 1 q=1/64:=by rw[e5,if_pos Av]
  have v2 : tm 2 q=0:=by
   dsimp only[wl] at Av;rw[e9,if_neg (by omega),if_neg (by omega)]
  rw[Xg,v0,v1,v2];rw[abs_le] at ZS;exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩
 have yR : ∀ WM WN : Fin r,wl WM=wl WN → WM=WN :=
  fun _ _ h=>f_ (by dsimp only[wl] at h;omega)
 have h1S : ∀ (A : xu r) (d:ℤ) (v:ℝ),0 ≤ v →
  ∑ q ∈ A,(if wl q - u0=d then v else 0) ≤ v:=fun A d v hv=>by
  by_cases UH : ∃ q ∈ A,wl q - u0=d
  · rcases UH with ⟨WL,hq₀,hd⟩
    rw[sum_eq_single WL (fun q _ Ys=>if_neg fun e=>Ys (yR _ _ (by omega)))
      (fun h=>absurd hq₀ h),if_pos hd]
  · rw[qh fun q hq=>if_neg fun e=>UH ⟨q,hq,e⟩];exact hv
 have yF : ∀ A : xu r,A ⊆ sW → ∀ g:ℤ → ℝ,(∀ z,0 ≤ g z) → ∀ B:ℕ → ℝ,Summable B →
  (∀ k:ℕ,∑ q ∈ A.filter (fun q=>(wl q-u0).natAbs≤2*(k+3)+1),
   g (wl q-u0) * |tm (k+3) q| ≤ B k) →
  ∑ q ∈ A,|Kp q| * g (wl q-u0) ≤
   (∑ q ∈ A,(|tm 0 q| + |tm 1 q| + |tm 2 q|)*g (wl q-u0)) + ∑' k:ℕ,B k:=by
  intro A hA g hg B Ca Fv;have Uv : ∀ q ∈ A,|Kp q| * g (wl q-u0) ≤
   (|tm 0 q| + |tm 1 q| + |tm 2 q|)*g (wl q-u0) +
    ∑' k:ℕ,g (wl q-u0) * |tm (k+3) q|:=fun q hq=>by
   obtain ⟨BC,Xg⟩:=XT q (hA hq)
   have h1 : |Kp q| ≤ |tm 0 q| + |tm 1 q| + |tm 2 q| + ∑' k:ℕ,|tm (k+3) q|:=by
    rw[Xg,abs_neg];refine (abs_add_le _ _).trans (add_le_add
     ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _)))
     (KP _ BC))
   refine (d_ h1 (hg _)).trans (H_ ?_)
   rw[add_mul,mul_comm (∑' k,_) (g _),tsum_mul_left]
  refine (L_ Uv).trans ?_
  rw[qc];refine add_le_add_right ?_ _
  rw[← Summable.tsum_finsetSum fun q hq=>(XT q (hA hq)).1.mul_left _]
  refine tsum_le_tsum (fun k=>?_)
   (summable_sum fun q hq=>(XT q (hA hq)).1.mul_left _) Ca
  refine (H_ ?_).trans (Fv k)
  symm;refine sum_subset (filter_subset _ A) fun q hq BR=>?_
  have hz : tm (k+3) q=0:=by
   by_contra Um
   exact BR (n_ ⟨hq,JZ (k+3) q (hA hq) Um⟩)
  rw[hz,abs_zero,mul_zero]
 have h15s : ∀ A : xu r,A ⊆ sW → ∀ g:ℤ → ℝ,(∀ z,0 ≤ g z) →
  ∑ q ∈ A,(|tm 0 q| + |tm 1 q| + |tm 2 q|)*g (wl q-u0) ≤
   (17/64:ℝ)*((if ∃ q ∈ A,wl q-u0 = -1 then g (-1) else 0) +
    (if ∃ q ∈ A,wl q - u0=1 then g 1 else 0)) +
   (9/512:ℝ)*((if ∃ q ∈ A,wl q-u0 = -3 then g (-3) else 0) +
    (if ∃ q ∈ A,wl q - u0=3 then g 3 else 0)) +
   (1/512:ℝ)*((if ∃ q ∈ A,wl q-u0 = -5 then g (-5) else 0) +
    (if ∃ q ∈ A,wl q - u0=5 then g 5 else 0)):=by
  intro A hA g hg;have ya : ∀ d:ℤ,∑ q ∈ A,(if wl q - u0=d then g d else 0) ≤
   if ∃ q ∈ A,wl q - u0=d then g d else 0:=fun d=>by
   split_ifs with UH
   · exact h1S A d (g d) (hg d)
   · rw[qh fun q hq=>if_neg fun e=>UH ⟨q,hq,e⟩]
  have Uv : ∀ q ∈ A,(|tm 0 q| + |tm 1 q| + |tm 2 q|)*g (wl q-u0) =
   (17/64:ℝ)*((if wl q-u0 = -1 then g (-1) else 0) +
    (if wl q - u0=1 then g 1 else 0)) +
   (9/512:ℝ)*((if wl q-u0 = -3 then g (-3) else 0) +
    (if wl q - u0=3 then g 3 else 0)) +
   (1/512:ℝ)*((if wl q-u0 = -5 then g (-5) else 0) +
    (if wl q - u0=5 then g 5 else 0)):=fun q hq=>by
   obtain ⟨e1,e5,e9⟩:=Zg q (hA hq);rw[e1,e5,e9]
   rcases show wl q-u0 = -5∨wl q-u0 = -3∨wl q-u0 = -1 ∨
    wl q - u0=1∨wl q - u0=3∨wl q - u0=5 ∨
    (wl q-u0 ≠ -5∧wl q-u0 ≠ -3∧wl q-u0 ≠ -1 ∧
     wl q - u0≠1∧wl q - u0≠3∧wl q - u0≠5) by omega with
    h | h | h | h | h | h | h
   all_goals dsimp only[wl] at h ⊢;first | (rw[h];norm_num) | simp[h]
  rw[C_ Uv];simp only[qc,← mul_sum];linarith [ya (-1),ya 1,ya (-3),ya 3,ya (-5),ya 5]
 have Zf : ∀ (c:ℕ) (b:Bool),c≤1 →
  ∑ q ∈ sW.filter (fun q=>if b then wl q+(c:ℤ) < u0 else u0+(c:ℤ) < wl q),
   |Kp q| ≤ if c=0 then 3160/10000 else 470/10000:=fun c b hc=>by
  set A:=sW.filter fun q=>if b then wl q+(c:ℤ) < u0 else u0+(c:ℤ) < wl q
  let a0:ℝ:=if c=0 then 2 else 174/100
  let ρ : ℝ:=if c=0 then 112/100 else 116/100
  have hρ : 0 < ρ ∧ ρ / 4<1∧0 < a0:=by
   rcases show c=0∨c=1 by omega with rfl|rfl<;>(dsimp[ρ,a0];norm_num)
  let B:ℕ → ℝ:=fun k=>(a0/64/(141/100))*(ρ / 4) ^ k
  have Ca : Summable B:=(xe (by have:=hρ.1;positivity) hρ.2.1).mul_left _
  rw[show ∑ q ∈ A,|Kp q| = ∑ q ∈ A,|Kp q| * 1 by simp only[mul_one]]
  refine (yF A (filter_subset _ _) (fun _=>1) (fun _=>zero_le_one) B Ca
   fun k=>?_).trans ?_
  · refine le_of_sq_le_sq ((BZ (k+3) (by omega) _
      ((filter_subset _ A).trans (filter_subset _ _)) (fun _=>1)).trans ?_)
      (by dsimp[B];have:=hρ.1;have:=hρ.2.2;positivity)
    simp only[one_pow,xy,mul_one]
    have AX : ((A.filter fun q=>(wl q-u0).natAbs≤2*(k+3)+1).card:ℝ) ≤
        ((k+4 - c:ℕ):ℝ):=by
      exact_mod_cast (xj
        (fun q : Fin r=>((wl q-u0).natAbs - (2*c+1))/2)
        (fun q hq=>mem_range.mpr (by
          rcases m_ hq with ⟨hA,Cn⟩;have g:=(m_ hA).2;have yB:=ho q
          dsimp only;rcases show c=0∨c=1 by omega with rfl|rfl <;>
            cases b<;>simp only[↓reduceIte,qa] at g<;>omega))
        (fun WM Vw WN Vx he=>by
          have c1:=(m_ (m_ Vw).1).2;have c2:=(m_ (m_ Vx).1).2
          have:=ho WM;have:=ho WN;dsimp at he;cases b<;>simp only[↓reduceIte,qa] at c1 c2 <;>
            exact yR WM WN (by omega))).trans (card_range _).le
    have Kj : ((k+4 - c:ℕ):ℝ) ≤ a0^2*(ρ ^ 2) ^ k:=by
      have hm : ∀ j m:ℕ,3 ≤ m → ((j+m:ℕ):ℝ)≤(m:ℝ)*((m+1:ℝ)/m) ^ j:=by
        intro j m hm;induction j with
        | zero=>norm_num
        | succ j ih =>
            have h1 : (1:ℝ)≤((m+1:ℝ)/m) ^ j :=
              one_le_pow₀ (by rw[le_div_iff₀ (by positivity)];linarith)
            rw[show j+1+m=(j+m)+1 by omega,Nat.cast_succ,pow_succ]
            have h2 : (m:ℝ)*(((m+1:ℝ)/m) ^ j*((m+1:ℝ)/m)) =
                ((m:ℝ)*((m+1:ℝ)/m) ^ j)+((m+1:ℝ)/m) ^ j:=by
              have DF : (m:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
              rw[mul_comm (m:ℝ),mul_assoc,div_mul_cancel₀ _ DF];ring
            rw[h2];exact add_le_add ih h1
      rcases show c=0∨c=1 by omega with rfl|rfl<;>(
        dsimp only[a0,ρ];refine (hm k _ (by omega)).trans (mul_le_mul (by norm_num)
          (K_ (by norm_num) (by norm_num) k) (by positivity) (by norm_num)))
    refine (a_ (AX.trans Kj) (by positivity)).trans ?_
    dsimp only[B];rw[pow_add (1/16:ℝ) k 3,mul_pow,
      show ((ρ / 4) ^ k)^2=(1/16:ℝ) ^ k*(ρ ^ 2) ^ k by
        rw[← pow_mul,mul_comm k 2,pow_mul,← mul_pow];congr 1;ring]
    rw[show (1/8:ℝ)*((1/16) ^ k*(1/16)^3)*(a0^2*(ρ ^ 2) ^ k) =
          ((1/8)*(1/16)^3)*(a0^2*((1/16) ^ k*(ρ ^ 2) ^ k)) by ring,
        show (a0/64/(141/100))^2*((1/16) ^ k*(ρ ^ 2) ^ k) =
          (1/64/(141/100))^2*(a0^2*((1/16) ^ k*(ρ ^ 2) ^ k)) by ring]
    exact d_ (by norm_num)
      (l_ (sq_nonneg a0) (l_ (P_ (by norm_num) _)
        (P_ (sq_nonneg ρ) _)))
  · have h1:=h15s A (filter_subset _ _) (fun _=>1) (fun _=>zero_le_one)
    rw[tsum_mul_left,xf (by have:=hρ.1;positivity) hρ.2.1]
    have hi : ∀ d:ℤ,(if ∃ q ∈ A,wl q - u0=d then (1:ℝ) else 0) ≤
        if (if b then d+(c:ℤ)<0 else (c:ℤ) < d) then 1 else 0:=fun d=>by
      by_cases UH : ∃ q ∈ A,wl q - u0=d
      · rw[if_pos UH];rcases UH with ⟨q,hq,he⟩;have g:=(m_ hq).2
        rw[if_pos (by cases b<;>simp only[↓reduceIte,qa] at g ⊢<;>omega)]
      · rw[if_neg UH];split_ifs<;>norm_num
    have:=hi (-1);have:=hi 1;have:=hi (-3);have:=hi 3;have:=hi (-5);have:=hi 5
    simp only[mul_one] at h1 ⊢
    rcases show c=0∨c=1 by omega with rfl|rfl<;>cases b <;>
      (dsimp[B,a0,ρ] at *;norm_num at *;linarith)
 have JQ:=wE sW Kp tm u0 wl ho yR BZ yF h15s;exact ⟨yD,JQ,by simpa using Zf 0 true (by omega),
   by simpa using Zf 0 false (by omega),by simpa using Zf 1 true (by omega),
   by simpa using Zf 1 false (by omega)⟩
private lemma wH {n : ℕ} (u : ℤ) : ∀ (L : List ((ℤ × ℕ × ℕ) × ℝ)), (L.map fst).Nodup →
 ∑ i : qD n, (vx u L i) ^ 2 ≤ (L.map fun e => e.2 ^ 2).sum
 | [], _ => by
  simp only [vx, qm, sum_nil, zero_pow (Nat.succ_ne_zero 1), sum_const_zero, le_rfl]
 | e :: es, hnd => by
  rcases List.nodup_cons.mp hnd with ⟨Ft, EW⟩
  have h0 : ∀ i : qD n, vx u [e] i * vx u es i = 0 := fun i => by
   by_cases h : (i.1.1.1.1.1:ℤ)=u+e.1.1∧i.1.1.1.2.1.1=e.1.2.1 ∧
    i.1.1.1.2.2.1=e.1.2.2
   · refine mul_eq_zero_of_right _ (by
       simp only[vx];exact List.sum_eq_zero fun x hx=>by
         rcases List.mem_map.mp hx with ⟨a,ha,rfl⟩;exact if_neg fun g=>Ft (by
           have Yu : e.1=a.1:=p_ (by omega)
             (p_ (h.2.1.symm.trans g.2.1) (h.2.2.symm.trans g.2.2))
           exact Yu▸List.mem_map_of_mem ha))
   · exact mul_eq_zero_of_left (by
       simp only[vx,ql,qm,qj,sum_nil, add_zero,if_neg h]) _
  have Qm : ∀ i : qD n,(vx u (e :: es) i)^2=(vx u [e] i)^2+(vx u es i)^2:=fun i=>by
   have he : vx u (e :: es) i=vx u [e] i+vx u es i:=by
    simp only[vx,ql,qm,qj,sum_nil,add_zero]
   rw[he,add_sq,mul_assoc,h0 i,mul_zero,add_zero]
  have Aa : ∑ i : qD n,(vx u [e] i)^2 ≤ e.2^2:=by
   by_cases hx : ∃ i : qD n,(i.1.1.1.1.1:ℤ)=u+e.1.1 ∧
    i.1.1.1.2.1.1=e.1.2.1∧i.1.1.1.2.2.1=e.1.2.2
   · rcases hx with ⟨Vy,hi₀⟩
     rw[sum_eq_single Vy (fun i _ Ys=>by
       have Gj : ¬((i.1.1.1.1.1:ℤ)=u+e.1.1∧i.1.1.1.2.1.1=e.1.2.1 ∧
           i.1.1.1.2.2.1=e.1.2.2):=fun ⟨g1,g2,g3⟩ => Ys (s_ (s_
         (s_ (p_ (f_ (by omega)) (p_
           (f_ (g2.trans hi₀.2.1.symm)) (f_ (g3.trans hi₀.2.2.symm)))))))
       simp only[vx,ql,qm,qj,sum_nil,add_zero, if_neg Gj];norm_num)
       (fun h=>absurd (w_ Vy) h)]
     simp only[vx,ql,qm,qj,sum_nil,add_zero, if_pos hi₀,le_rfl]
   · rw[qh fun i _=>by
       simp only[vx,ql,qm,qj,sum_nil,add_zero,
         if_neg fun g=>hx ⟨i,g⟩];norm_num];exact sq_nonneg _
  simp_rw [Qm,qc,ql,qj];exact add_le_add Aa (wH u es EW)
private lemma wI {n : ℕ} (k : ℕ) (w : qD n → ℝ) : ∑ i : qD n, ((vd n (2 * k + 1)).mulVec w i) ^ 2 ≤
 (1 / 2 : ℝ) ^ (2 * k + 1) * ∑ i : qD n, (w i) ^ 2 := by
 have hp:=(kZ (n:=n) one_pos one_pos k w).2
 simp only[qV,inv_one,max_self,one_pow,one_mul,mul_one] at hp;exact hp.trans (H_ (by rw[pow_succ]))
private lemma wJ {ι : Type*} [Fintype ι] {r : ℕ}
 (eqb : ι → ι → Bool) (Uk : ∀ a b, eqb a b = true ↔ a = b)
 (A : Matrix ι ι ℝ) (hA : ∀ v : ι → ℝ, ∑ i, (A.mulVec v i) ^ 2 = (1 / 2 : ℝ) * ∑ j, (v j) ^ 2)
 (M : ℕ → Matrix ι ι ℝ)
 (hM : ∀ t : ℕ, 1 ≤ t → ∀ w : ι → ℝ, ∑ i, ((M t).mulVec w i) ^ 2 ≤
  (1 / 2 : ℝ) ^ (4 * t - 1) * ∑ i, (w i) ^ 2)
 (vL : ι → ℝ) (hL : ∑ i, (vL i) ^ 2 ≤ 1 / 8)
 (sW : xu r) (ib : Fin r → ι) (tm : ℕ → Fin r → ℝ)
 (EI : ∀ t : ℕ, 1 ≤ t → ∀ q, tm t q = dotProduct vL ((M t).mulVec (fun k => A k (ib q))))
 (XZ : ∀ WM ∈ sW, ∀ WN ∈ sW, ib WM = ib WN → WM = WN)
 (t : ℕ) (ht : 1 ≤ t) (S : xu r) (hS : S ⊆ sW) (c : Fin r → ℝ) :
 (∑ q ∈ S, c q * |tm t q|) ^ 2 ≤ (1 / 8 : ℝ) * (1 / 16 : ℝ) ^ t * ∑ q ∈ S, c q ^ 2 := by
 let sg : Fin r → ℝ:=fun q=>if 0 ≤ tm t q then 1 else -1
 let f0 : ι → ℝ:=fun j => ∑ q ∈ S,if eqb j (ib q) then c q*sg q else 0
 let w : ι → ℝ:=A.mulVec f0
 have KC : ∀ q,sg q*tm t q = |tm t q|:=fun q=>by
  dsimp only[sg];split_ifs with h
  · rw[one_mul,abs_of_nonneg h]
  · rw[neg_one_mul,abs_of_neg (lt_of_not_ge h)]
 have KL : ∑ q ∈ S,c q * |tm t q| = dotProduct vL ((M t).mulVec w):=by
  have h1 : ∀ q ∈ S,c q * |tm t q| =
   (c q*sg q)*dotProduct vL ((M t).mulVec (fun k=>A k (ib q))) :=
   fun q _=>by rw[← EI t ht q,mul_assoc,KC]
  have hw : ∀ k,w k = ∑ q ∈ S,(c q*sg q)*A k (ib q):=fun k=>by
   dsimp only[w,f0,mulVec,dotProduct];simp only[mul_sum];rw[sum_comm];refine C_ fun q _ =>
    (sum_eq_single (ib q)
     (fun _ _ h=>by rw[if_neg (mt (Uk _ _).mp h),mul_zero])
     (fun h=>absurd (w_ _) h)).trans ?_
   rw[if_pos ((Uk _ _).mpr rfl),mul_comm]
  rw[C_ h1];dsimp only[dotProduct,mulVec];simp_rw [hw,mul_sum];rw[sum_comm]
  refine C_ fun i _=>?_
  rw[sum_comm];exact C_ fun j _=>C_ fun q _=>by ring
 have GR : ∑ j : ι,(f0 j)^2 = ∑ q ∈ S,c q^2:=by
  have hj : ∀ j : ι,(f0 j)^2 = ∑ q ∈ S,if eqb j (ib q) then c q^2 else 0:=fun j=>by
   dsimp only[f0];by_cases UH : ∃ q ∈ S,j=ib q
   · rcases UH with ⟨WL,hq₀,rfl⟩
     have Us : ∀ q ∈ S,q≠WL → eqb (ib WL) (ib q)≠true :=
       fun q hq Ys e=>Ys (XZ _ (hS hq) _ (hS hq₀) ((Uk _ _).mp e).symm)
     rw[sum_eq_single WL (fun q hq Ys=>if_neg (Us q hq Ys))
         (fun h=>absurd hq₀ h),
       sum_eq_single WL (fun q hq Ys=>if_neg (Us q hq Ys))
         (fun h=>absurd hq₀ h),
       if_pos ((Uk _ _).mpr rfl),if_pos ((Uk _ _).mpr rfl),mul_pow,
       show sg WL^2=1 by dsimp only[sg];split_ifs<;>norm_num,mul_one]
   · have Us : ∀ q ∈ S,eqb j (ib q)≠true:=fun q hq e=>UH ⟨q,hq,(Uk _ _).mp e⟩
     rw[qh fun q hq=>if_neg (Us q hq), qh fun q hq=>if_neg (Us q hq)];norm_num
  simp_rw [hj];rw[sum_comm];exact C_ fun q _ =>
   (sum_eq_single (ib q) (fun _ _ h=>if_neg (mt (Uk _ _).mp h))
    (fun h=>absurd (w_ _) h)).trans (if_pos ((Uk _ _).mpr rfl))
 have hT:=hM t ht w;rw[hA f0,GR] at hT;rw[KL]
 have hp : (1/16:ℝ) ^ t=(1/2:ℝ)^(4*t-1)*(1/2):=by
  have e : 4*t=(4*t-1)+1:=by omega
  rw[show (1/16:ℝ)=(1/2:ℝ)^4 by norm_num,← pow_mul];nth_rw 1 [e];rw[pow_succ]
 refine ((sum_mul_sq_le_sq_mul_sq univ _ _).trans
  (mul_le_mul hL hT (sum_nonneg fun _ _=>sq_nonneg _) (by norm_num))).trans ?_
 rw[hp];linarith
private lemma wK {n : ℕ} (i j : qD n) (Um : v9 n i j ≠ 0) :
 (i.1.1.1.2.2.1 % 2 = 0 → j.1.1.1.2.2.1 % 2 = 1 ∧
  ((j.1.1.1.1.1 : ℤ) - i.1.1.1.1).natAbs = 1 ∧ j.1.1.1.2.1.1 = i.1.1.1.2.1.1) ∧
 (i.1.1.1.2.2.1 % 2 = 1 → j.1.1.1.2.2.1 % 2 = 0 ∧
  j.1.1.1.1 = i.1.1.1.1 ∧ ((j.1.1.1.2.1.1 : ℤ) - i.1.1.1.2.1.1).natAbs = 1) := by
 simp only[v9,Matrix.neg_apply,mul_apply,neg_ne_zero] at Um;obtain ⟨k,_,CE⟩:=qs Um
 have Gf : k=i∨k=qP i:=by
  have ha : vA n k i≠0:=by
   simpa [qU,qb] using qw CE
  rcases jA k i ha with rfl|he
  · exact A_ rfl
  · exact B_ (by rw[he,z4])
 have ZI : k.1.1.1.1=i.1.1.1.1∧k.1.1.1.2.1=i.1.1.1.2.1 ∧
  k.1.1.1.2.2.1 % 2=i.1.1.1.2.2.1 % 2:=by
  rcases Gf with rfl|rfl
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,by dsimp[qP];omega⟩
 have Bl:=qt CE;rw[jB k j] at Bl;split_ifs at Bl with hc
 swap;· exact absurd rfl Bl
 have hkd:=k.1.1.1.2.2.2;have Fn:=j.1.1.1.2.2.2;have EM:=kk j.1.1.1.2.2
 have h1:=xw ZI.1;have h2:=xw ZI.2.1
 dsimp only[qK,Equiv.coe_fn_mk] at hc;simp only[ext_iff] at hc ⊢
 refine ⟨fun h0=>?_,fun AR=>?_⟩ <;>
  (rcases hc with ⟨_,⟨_,_,_⟩|⟨_,_,_⟩⟩|⟨_,⟨_,_,_⟩|⟨_,_,_⟩⟩<;>omega)
private lemma wL {n : ℕ} (jp : qD n) (u0 : ℤ)
 (Up : (jp.1.1.1.1.1 : ℤ) = u0 ∧ jp.1.1.1.2.1.1 = 1 ∧ jp.1.1.1.2.2.1 = 2)
 (m : ℕ) (pw : ℤ)
 (Um : dotProduct (vd n m jp)
  (vx pw [((0, 1, 3), 1 / 2), ((0, 1, 1), -1 / 2)]) ≠ 0) :
 m % 4 = 1 ∧ (pw - u0).natAbs ≤ (m + 1) / 2 := by
 have hvS : ∀ (k:ℕ) (j : qD n), vd n k jp j≠0 → j.1.1.1.2.2.1 % 2=k % 2 ∧
  ((j.1.1.1.1.1:ℤ)-u0).natAbs≤(k+1)/2∧(j.1.1.1.2.1.1+k/2) % 2=1:=by
  intro k;induction k with
  | zero =>
   intro j hz;rw[vd,one_apply] at hz;by_cases h : jp=j
   · subst h
     exact ⟨by rw[Up.2.2],by rw[Up.1,sub_self];exact Nat.zero_le _,by rw[Up.2.1]⟩
   · exact absurd (if_neg h) hz
  | succ k ih =>
   intro j hz;rw[vf,mul_apply] at hz;obtain ⟨i,_,Yy⟩:=qs hz;obtain ⟨_,_,_⟩:=ih i (qw Yy)
   have A9:=wK i j (qt Yy);by_cases hm : k % 2=0
   · obtain ⟨_,_,_⟩:=A9.1 (by omega);omega
   · obtain ⟨_,g2,_⟩:=A9.2 (by omega);have:=xw g2;omega
 obtain ⟨j,_,hj⟩:=qs Um;obtain ⟨hd,As,AP⟩:=hvS m j (qw hj);have hr:=qt hj
 simp only[vx,ql,qm,qj,sum_nil,add_zero] at hr
 have El : (j.1.1.1.1.1:ℤ)=pw∧j.1.1.1.2.1.1=1:=by
  split_ifs at hr<;>first | omega | norm_num at hr
 have Fn : j.1.1.1.2.2.1 % 2=1:=by split_ifs at hr<;>first | omega | norm_num at hr
 rw[El.1] at As;rw[El.2] at AP;omega
private lemma wM {ι : Type*} [Fintype ι]
 (T A B : Matrix ι ι ℝ) (hM : B = A * T) (i : ι) (w z : ι → ℝ)
 (h : A i = w) (h2 : T.vecMul w = z) :
 B i = z := by rw [← h2, ← h, hM]; rfl
private lemma wN {ι : Type*} [Fintype ι] (T A B : Matrix ι ι ℝ) (hM : B = T * A) (v w z : ι → ℝ)
 (h : A.mulVec v = w) (h2 : T.mulVec w = z) :
 B.mulVec v = z := by rw [hM, ← mulVec_mulVec, h, h2]
private lemma wO {ι : Type*} [Fintype ι]
 (Tab Ta Tb A : Matrix ι ι ℝ) (hM : Tab = Ta * Tb) (i j : ι) :
 (Tab * A) i j = dotProduct (Ta i) (Tb.mulVec (fun k => A k j)) := by
 rw[hM,qx];rfl
private lemma wP {ι : Type*} [Fintype ι]
 (Mm Ma Mb : Matrix ι ι ℝ) (hM : Ma * Mb = Mm) (vL v : ι → ℝ) :
 dotProduct vL (Mm.mulVec v) = dotProduct vL (Ma.mulVec (Mb.mulVec v)) := by
 rw[mulVec_mulVec,hM]
private lemma wQ {n : ℕ} (jp : qD n) (u0 : ℤ)
 (Up : (jp.1.1.1.1.1 : ℤ) = u0 ∧ jp.1.1.1.2.1.1 = 1 ∧ jp.1.1.1.2.2.1 = 2)
 (UL : 12 ≤ u0 ∧ u0 + 12 ≤ (n : ℤ) ∧ u0 % 2 = 1) :
 let zL (k : ℕ) := Nat.rec [((0, 1, 2), (1 : ℝ))] (fun _ => xG xX) k
 ∀ k ≤ 5, vd n k jp = vx u0 (zL k) ∧ vz (zL k) k 1 := by
 intro zL k;induction k with
 | zero =>
  intro _;refine ⟨funext fun i=>?_,fun e he=>?_⟩
  · have hL : vd n 0 jp i=if i=jp then 1 else 0:=by
      rw[vd,one_apply];exact if_congr eq_comm rfl rfl
    have hR : vx u0 (zL 0) i =
        if (i.1.1.1.1.1:ℤ)=u0∧i.1.1.1.2.1.1=1∧i.1.1.1.2.2.1=2 then 1 else 0:=by
      change (if (i.1.1.1.1.1:ℤ)=u0+0∧_ then (1:ℝ) else 0)+0=_
      rw[add_zero,add_zero]
    rw[hL,hR];refine if_congr ⟨fun h=>h▸Up,fun ⟨a,b,g⟩ =>
      s_ (s_ (s_ (p_ (f_ (by have:=Up.1;omega))
        (p_ (f_ (b.trans Up.2.1.symm)) (f_ (g.trans Up.2.2.symm))))))⟩ rfl rfl
  · rcases List.mem_singleton.mp he with rfl;dsimp only;omega
 | succ k ih =>
  intro hk;obtain ⟨Yu,Cs⟩:=ih (by omega)
  have X8:=(wB (n:=n) u0 UL.1 UL.2.1 k 1 (by omega) (zL k) Cs).1
  exact ⟨wM (v9 n) (vd n k) (vd n (k+1)) (vf n k) jp _ _ Yu (X8.1 UL.2.2 rfl),X8.2⟩
private lemma wR {n : ℕ} (pw : ℤ) (v : qD n → ℝ)
 (h1 : 12 ≤ pw) (h2 : pw + 12 ≤ (n : ℤ)) (h3 : pw % 2 = 0)
 (hv : v = vx pw [((0, 1, 3), (1 / 2 : ℝ)), ((0, 1, 1), -1 / 2)]) :
 let zR (k : ℕ) := Nat.rec [((0, 1, 3), (1 / 2 : ℝ)), ((0, 1, 1), -1 / 2)]
  (fun _ => xG zC) k
 ∀ k ≤ 4, (vd n k).mulVec v = vx pw (zR k) ∧ vz (zR k) k 0 := by
 intro zR k;induction k with
 | zero =>
  intro _;refine ⟨by rw[vd,one_mulVec,hv];rfl,fun e he=>?_⟩
  rcases List.mem_cons.mp he with rfl|h
  · dsimp only;omega
  · rcases List.mem_singleton.mp h with rfl;dsimp only;omega
 | succ k ih =>
  intro hk;obtain ⟨Yu,Cs⟩:=ih (by omega)
  have X8:=(wB (n:=n) pw h1 h2 k 0 (by omega) (zR k) Cs).2
  exact ⟨wN (v9 n) (vd n k) (vd n (k+1)) (vg n k) _ _ _ Yu (X8.1 h3 rfl),X8.2⟩
private lemma wS {n : ℕ} (ib : qD n) (pw : ℤ)
 (hi : (ib.1.1.1.1.1 : ℤ) = pw ∧ ib.1.1.1.2.1.1 = 1 ∧ ib.1.1.1.2.2.1 = 3) :
 (fun i => qU n i ib) = vx pw [((0, 1, 3), 1 / 2), ((0, 1, 1), -1 / 2)] := funext fun i => by
 have KE : ∀ {a b : qD n},(a.1.1.1.1.1:ℤ)=b.1.1.1.1.1 →
  a.1.1.1.2.1.1=b.1.1.1.2.1.1 → a.1.1.1.2.2.1=b.1.1.1.2.2.1 → a=b:=fun h1 h2 h3 =>
  s_ (s_ (s_ (p_
   (f_ (by omega)) (p_ (f_ h2) (f_ h3)))))
 have hL : qU n i ib=(1/2:ℝ)*vA n ib i:=rfl
 have hR : vx pw [((0,1,3),1/2),((0,1,1),-1/2)] i =
  (if (i.1.1.1.1.1:ℤ)=pw∧i.1.1.1.2.1.1=1∧i.1.1.1.2.2.1=3 then (1/2:ℝ) else 0) +
  (if (i.1.1.1.1.1:ℤ)=pw∧i.1.1.1.2.1.1=1∧i.1.1.1.2.2.1=1 then -1/2 else 0):=by
  change (if (i.1.1.1.1.1:ℤ)=pw+0∧_ then _ else 0) +
   ((if (i.1.1.1.1.1:ℤ)=pw+0∧_ then _ else 0)+0)=_
  rw[add_zero,add_zero]
 rw[hL,hR];by_cases h1 : i=ib
 · subst h1;rw[(kD _).1,hi.1,hi.2.1,hi.2.2];norm_num
 · by_cases h2 : i=qP ib
   · subst h2
     have ho : vA n ib (qP ib) = -1:=by
       dsimp[vA,qP,qK,zE,qF];simp[hi.2.2]
     have Gx : (qP ib).1.1.1.2.2.1=1:=by dsimp[qP];rw[hi.2.2]
     rw[ho,show ((qP ib).1.1.1.1.1:ℤ)=pw from hi.1,
       show (qP ib).1.1.1.2.1.1=1 from hi.2.1,Gx];norm_num
   · rw[show vA n ib i=0 by by_contra hz;exact (jA _ _ hz).elim h1 h2,
       mul_zero,if_neg fun ⟨_,_,_⟩ => h1 (KE (by have:=hi.1;omega)
         (by have:=hi.2.1;omega) (by have:=hi.2.2;omega)),
       if_neg fun ⟨_,_,_⟩ => h2 (KE (by dsimp[qP];have:=hi.1;omega)
         (by dsimp[qP];have:=hi.2.1;omega)
         (by dsimp[qP];rw[hi.2.2];omega)),zero_add]
private lemma wT {n : ℕ} (vL2 vR2 : qD n → ℝ) (hL : ∑ i : qD n, (vL2 i) ^ 2 ≤ 1 / 8)
 (hR : ∑ i : qD n, (vR2 i) ^ 2 ≤ 1 / 16)
 (t : ℕ) (ht : 1 ≤ t) (x : ℝ)
 (hx : x = dotProduct vL2 ((vd n (2 * (2 * t - 2) + 1)).mulVec vR2)) :
 |x| ^ 2 ≤ (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ t := by
 rw[sq_abs,hx];refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
 have hT:=(wI (2*t-2) vR2).trans
  (a_ hR (P_ (by norm_num) _))
 refine (mul_le_mul hL hT (sum_nonneg fun _ _=>sq_nonneg _)
  (by norm_num)).trans (H_ ?_)
 rw[show (1/16:ℝ) ^ t=(1/2:ℝ)^(4*t) by
  rw[show (1/16:ℝ)=(1/2:ℝ)^4 by norm_num,← pow_mul],
  show 4*t=(2*(2*t-2)+1)+3 by omega,pow_add];ring
private lemma wU (f : ℕ → ℝ) (x : ℝ) (hs : Summable f)
 (Cx : Summable fun m => |f m|) (hx : x = -(∑' m, f m)) (hv : ∀ m, f m ≠ 0 → m % 4 = 1) :
 Summable (fun k => |f (4 * (k + 3) + 1)|) ∧
  x = -(f 1 + f 5 + f 9 + ∑' k, f (4 * (k + 3) + 1)) := by
 have hi : Injective (fun t:ℕ => 4*t+1):=fun _ _ h=>by dsimp only at h;omega
 have Du : Summable (fun t=>f (4*t+1)):=hs.comp_injective hi
 have UU : Summable (fun t => |f (4*t+1)|):=Cx.comp_injective hi
 have EJ : (∑' m,f m) = ∑' t,f (4*t+1) :=
  (hi.tsum_eq fun m hz=>⟨m/4,show 4*(m/4)+1=m by have:=hv m hz;omega⟩).symm
 refine ⟨UU.comp_injective (add_left_injective 3),?_⟩
 rw[hx,EJ,← Du.sum_add_tsum_nat_add 3,sum_range_succ,sum_range_succ, sum_range_one,add_assoc]
private lemma wV {n : ℕ} (u pw : ℤ) (vL vR : qD n → ℝ)
 (hL : vL = vx u (Nat.rec [((0, 1, 2), (1 : ℝ))] (fun _ => xG xX) 2))
 (hR : vR = vx pw (Nat.rec [((0, 1, 3), (1 / 2 : ℝ)), ((0, 1, 1), -1 / 2)]
  (fun _ => xG zC) 2)) :
 (∑ i, (vL i) ^ 2 ≤ 1 / 8) ∧ (∑ i, (vR i) ^ 2 ≤ 1 / 16) := by
 refine ⟨?_,?_⟩
 · have e:=wD.1;dsimp only at e
   rw[hL,e];refine (wH u _ ?_).trans (by norm_num)
   refine List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩
   intro h;have:=c_ fst (List.mem_singleton.mp h);dsimp only at this;omega
 · have e:=wD.2.1;dsimp only at e
   rw[hR,e];refine (wH pw _ ?_).trans (by norm_num)
   simp only[List.map,List.nodup_cons,List.mem_cons,not_mem_nil,or_false,
     Prod.mk.injEq,not_or,List.nodup_nil,and_true];norm_num
private lemma wW {n : ℕ} (u0 pw : ℤ)
 (UL : 12 ≤ u0 ∧ u0 + 12 ≤ (n : ℤ) ∧ u0 % 2 = 1) (AW : pw % 2 = 0)
 (f : ℕ → ℝ) (hv : ∀ m, f m ≠ 0 → (pw - u0).natAbs ≤ (m + 1) / 2)
 (he : (pw - u0).natAbs ≤ 5 → ∀ b ≤ 4, f ((b + 1) + b) =
  vy (Nat.rec [((0, 1, 2), (1 : ℝ))] (fun _ => xG xX) (b + 1))
   (Nat.rec [((0, 1, 3), (1 / 2 : ℝ)), ((0, 1, 1), -1 / 2)] (fun _ => xG zC) b)
   (pw - u0)) :
 let s := pw - u0
 f 1 = (if s = -1 ∨ s = 1 then 1 / 4 else 0) ∧
 f 5 = (if s = -1 ∨ s = 1 then 1 / 64 else if s = -3 ∨ s = 3 then -1 / 64 else 0) ∧
 f 9 = (if s = -3 ∨ s = 3 then -1 / 512 else if s = -5 ∨ s = 5 then 1 / 512 else 0) := by
 intro s;by_cases CX : s.natAbs≤5
 · rw[show f 1=_ from he CX 0 (by omega),show f 5=_ from he CX 2 (by omega),
     show f 9=_ from he CX 4 (by omega)]
   exact wD.2.2 s (by have:=UL.2.2;dsimp only[s] at CX ⊢;omega)
 · have h0 : ∀ m≤9,f m=0:=fun m hm=>by by_contra hz;have:=hv m hz;omega
   have Cl : ¬(s = -1∨s=1) ∧ ¬(s = -3∨s=3) ∧ ¬(s = -5∨s=5):=by omega
   rw[h0 1 (by omega),h0 5 (by omega),h0 9 (by omega),
     if_neg Cl.1,if_neg Cl.1,if_neg Cl.2.1,if_neg Cl.2.1,if_neg Cl.2.2]
   exact ⟨rfl,rfl,rfl⟩
private lemma wX {n : ℕ} :
 (∀ v : qD n → ℝ, ∑ i, ((qU n).mulVec v i) ^ 2 = (1 / 2 : ℝ) * ∑ j, (v j) ^ 2) ∧
 (∀ t : ℕ, 1 ≤ t → ∀ w : qD n → ℝ, ∑ i, ((vd n (4 * t - 1)).mulVec w i) ^ 2 ≤
  (1 / 2 : ℝ) ^ (4 * t - 1) * ∑ i, (w i) ^ 2) :=
 ⟨fun v => by
  have h:=kY 1 1 v;have u : ∀ f : qD n → ℝ,qV 1 1 f = ∑ i,(f i) ^ 2 :=
   fun _ => C_ fun _ _ => by rw[one_pow,one_pow,one_mul,one_mul]
  rwa [u,u] at h,
  fun t _ w => by
   simpa only[show 2 * (2 * t - 1) + 1 = 4 * t - 1 by omega] using wI (2 * t - 1) w⟩
private lemma wY {n : ℕ} (Yp : 3 ≤ n) : (∀ p : xo n, 2 * p.1 < n - 1 →
 let jp : qD n := (qK n).symm (qT Yp p)
 (jp.1.1.1.1.1 : ℤ) = 2 * (p.1 : ℤ) + 1 ∧ jp.1.1.1.2.1.1 = 1 ∧ jp.1.1.1.2.2.1 = 2) ∧
 (∀ q : xo n, 2 * q.1 + 1 < n - 1 → ((qJ Yp q).1.1.1.1.1 : ℤ) = 2 * (q.1 : ℤ) + 2 ∧
  (qJ Yp q).1.1.1.2.1.1 = 1 ∧ (qJ Yp q).1.1.1.2.2.1 = 3) :=
 ⟨fun p hp => by
  have hc : (q1 Yp ⟨2 * p.1,by omega⟩).1.1.1 = 2 * p.1 + 1 ∧
      (q1 Yp ⟨2 * p.1,by omega⟩).1.2.1.1 = 1 ∧ (q1 Yp ⟨2 * p.1,by omega⟩).1.2.2.1 = 3:=by
    dsimp only[q1,qB];rw[dif_pos hp];exact ⟨rfl,rfl,rfl⟩
  have hf : (zE (qT Yp p).1.1.1.2.2).1=2:=by
   rw[show (qT Yp p).1.1.1.2.2=3 from f_ hc.2.2];rfl
  exact ⟨by change ((q1 Yp ⟨2*p.1,by omega⟩).1.1.1:ℤ)=_;rw[hc.1];omega, hc.2.1,hf⟩,
  fun q hq=>by
   dsimp only[qJ,q1,qB];rw[dif_pos hq];exact ⟨by dsimp only;omega,rfl,rfl⟩⟩
private lemma wZ {n : ℕ} (hn : 2400 ≤ n) :
 let Yp : 3 ≤ n := by omega
 let r:=2*(n-1);let sW : xu r:=u_ fun q=>2*q.1+1 < n - 1
 let wl : Fin r → ℤ:=fun q=>2*(q.1:ℤ)+2
 ∀ p : Fin r,1148≤2*p.1 → 2*p.1+1148 < n-1 →
  let u0:ℤ:=2*(p.1:ℤ)+1
  (∀ q ∈ sW,(wl q-u0).natAbs=1 → (25/96:ℝ) ≤ -qC Yp p q ∧ |qC Yp p q| ≤ 13/48) ∧
  (∀ W1:ℤ,(W1=1∨W1 = -1) →
   ∑ q ∈ sW,|qC Yp p q| * (69/50:ℝ)^(W1*(wl q-u0))≤7415/10000) ∧
  (∑ q ∈ sW.filter (fun q=>wl q < u0),|qC Yp p q| ≤ 3160/10000) ∧
  (∑ q ∈ sW.filter (fun q=>u0 < wl q),|qC Yp p q| ≤ 3160/10000) ∧
  (∑ q ∈ sW.filter (fun q=>wl q+1 < u0),|qC Yp p q| ≤ 470/10000) ∧
  (∑ q ∈ sW.filter (fun q=>u0+1 < wl q),|qC Yp p q| ≤ 470/10000):=by
 intro Yp r sW wl p AY CG u0;set jp : qD n:=(qK n).symm (qT Yp p)
 have Up:=(wY Yp).1 p (by omega);have EN : ∀ q ∈ sW,((qJ Yp q).1.1.1.1.1:ℤ)=wl q ∧
     (qJ Yp q).1.1.1.2.1.1=1∧(qJ Yp q).1.1.1.2.2.1=3 :=
   fun q hq=>(wY Yp).2 q (m_ hq).2
 let YH : Fin r → qD n → ℝ:=fun q i=>qU n i (qJ Yp q)
 have J1 : ∀ q ∈ sW, YH q=vx (wl q) [((0,1,3),1/2),((0,1,1),-1/2)] :=
  fun q hq=>wS (qJ Yp q) (wl q) (EN q hq)
 let xV:ℕ → Fin r → ℝ:=fun m q=>(vd n m*qU n) jp (qJ Yp q)
 have kR : ∀ (a b:ℕ) (q : Fin r),
  xV (a+b) q=dotProduct (vd n a jp) ((vd n b).mulVec (YH q)) :=
  fun a b q=>wO _ _ _ (qU n) (ve n a b) jp (qJ Yp q)
 have kQ : ∀ (m:ℕ) (q : Fin r),q ∈ sW → xV m q≠0 →
  m % 4=1∧(wl q-u0).natAbs≤(m+1)/2:=fun m q hq Um=>by
  change dotProduct (vd n m jp) (YH q)≠0 at Um;rw[J1 q hq] at Um;exact wL jp u0 Up m (wl q) Um
 let zL:ℕ → List ((ℤ × ℕ × ℕ) × ℝ):=fun k=>Nat.rec [((0,1,2),1)] (fun _=>xG xX) k
 let zR:ℕ → List ((ℤ × ℕ × ℕ) × ℝ):=fun k =>
  Nat.rec [((0,1,3),1/2),((0,1,1),-1/2)] (fun _=>xG zC) k
 have Qb : 12 ≤ u0∧u0+12≤(n:ℤ)∧u0 % 2=1:=by dsimp[u0];omega
 have yt:=wQ jp u0 Up Qb;have Qj : ∀ q : Fin r,q ∈ sW → (wl q-u0).natAbs≤6 → ∀ k≤4,
  (vd n k).mulVec (YH q)=vx (wl q) (zR k)∧vz (zR k) k 0 :=
  fun q hq UG=>wR (wl q) (YH q) (by dsimp[wl,u0] at UG ⊢;omega)
   (by dsimp[wl,u0] at UG ⊢;omega) (by dsimp[wl];omega) (J1 q hq)
 have Zg : ∀ q ∈ sW,
  let s:=wl q - u0
  xV 1 q=(if s = -1∨s=1 then 1/4 else 0) ∧
  xV 5 q=(if s = -1∨s=1 then 1/64 else if s = -3∨s=3 then -1/64 else 0) ∧
  xV 9 q=(if s = -3∨s=3 then -1/512 else if s = -5∨s=5 then 1/512 else 0) :=
  fun q hq=>wW u0 (wl q) Qb (by dsimp only[wl];omega) (xV · q)
    (fun m hz=>(kQ m q hq hz).2) fun CX b hb=>by
      rw[kR,(yt (b+1) (by omega)).1,(Qj q hq (by omega) b hb).1]
      exact wC u0 (wl q) Qb.1 Qb.2.1 Qb.2.2 (b+1) (by omega) _ _
        (yt (b+1) (by omega)).2
 clear J1;let tm:ℕ → Fin r → ℝ:=fun t q=>xV (4*t+1) q
 have XT : ∀ q ∈ sW,Summable (fun k:ℕ => |tm (k+3) q|) ∧
  qC Yp p q = -(tm 0 q+tm 1 q+tm 2 q + ∑' k:ℕ,tm (k+3) q):=fun q hq=>by
  obtain ⟨hs,Cx,Yu⟩:=(kB n).2 jp (qJ Yp q);exact wU (xV · q) (qC Yp p q) hs Cx (c_ Neg.neg Yu)
   fun m hz=>(kQ m q hq hz).1
 have h2L : ∑ i : qD n,(vd n 2 jp i)^2≤1/8:=(wV u0 u0 _ _ (yt 2 (by omega)).1 rfl).1
 have EA : ∀ t:ℕ,1 ≤ t → ∀ q ∈ sW,(wl q-u0).natAbs=1 →
  |tm t q| ^ 2≤(1/16:ℝ)*(1/16:ℝ) ^ t:=fun t ht q hq h1=>by
  have Gs : ∑ i : qD n,((vd n 2).mulVec (YH q) i)^2≤1/16 :=
   (wV u0 (wl q) _ _ (yt 2 (by omega)).1
     (Qj q hq (by omega) 2 (by omega)).1).2
  have EI : tm t q=dotProduct (vd n 2 jp)
   ((vd n (2*(2*t-2)+1)).mulVec ((vd n 2).mulVec (YH q))):=by
   have h0 : tm t q=dotProduct (vd n 2 jp)
    ((vd n (4*t-1)).mulVec (YH q)) :=
    (c_ (xV · q) (by omega)).trans (kR 2 (4*t-1) q)
   exact h0.trans (wP _ _ _
   ((ve n _ _).symm.trans (c_ (vd n) (by omega))) _ _)
  exact wT _ _ h2L Gs t ht _ EI
 clear yt Qj;obtain ⟨CQ,E4⟩:=@wX n;have BZ:=wJ (fun a b : qD n=>(a.1.1.1.1.1 == b.1.1.1.1.1) &&
  ((a.1.1.1.2.1.1 == b.1.1.1.2.1.1) && (a.1.1.1.2.2.1 == b.1.1.1.2.2.1)))
  (fun a b=>by
   simp only[Bool.and_eq_true,beq_iff_eq];exact ⟨fun ⟨e1,e2,e3⟩ => s_ (s_ (s_
    (p_ (f_ e1) (p_ (f_ e2) (f_ e3))))), fun h=>by subst h;exact ⟨rfl,rfl,rfl⟩⟩)
  (qU n) CQ (fun t=>vd n (4*t-1)) E4
  (vd n 2 jp) h2L sW (qJ Yp) tm
  (fun t ht q=>(c_ (xV · q) (by omega)).trans (kR 2 (4*t-1) q))
  (fun WM h1 WN h2 he=>f_ (by
   have u1:=(EN WM h1).1;have u2:=(EN WN h2).1;rw[he] at u1;dsimp[wl] at u1 u2;omega))
 have JZ : ∀ t q,q ∈ sW → tm t q≠0 → (wl q-u0).natAbs≤2*t+1 :=
  fun t q hq Um=>by have:=(kQ (4*t+1) q hq Um).2;omega
 exact wG sW (qC Yp p) tm u0 (by dsimp[u0];omega) Zg
   XT BZ EA JZ
private def zQ {n : ℕ} (p : xo n) : ℝ := if (2 * p.1) / (n - 1) < 2 then -1 else 1
private lemma w4 {n : ℕ} (hn : 2400 ≤ n) (Yp : 3 ≤ n) (p : xo n) (sw : xt n)
 (wn : ∀ q ∈ sw, jw (2 * (n - 1)) p q = 2 * (q.1 : ℤ) + 1 - 2 * p.1)
 (n' : ℕ) (CM : 2400 ≤ n') (WH : Fin (2 * (n' - 1))) (ε : ℤ)
 (W2 : xo n → Fin (2 * (n' - 1))) (J : ℝ)
 (hp₀1 : 1148 ≤ 2 * WH.1) (hp₀2 : 2 * WH.1 + 1148 < n' - 1) (hε : ε = 1 ∨ ε = -1)
 (hδ0 : 0 ≤ J) (hδ : J ≤ 8 * (1 / 2 : ℝ) ^ 574)
 (Yv : ∀ q ∈ sw, 2 * (W2 q).1 + 1 < n' - 1 ∧
  2 * ((W2 q).1 : ℤ) + 2 - (2 * WH.1 + 1) = ε * (2 * (q.1 : ℤ) + 1 - 2 * p.1) ∧
  ((jw (2 * (n - 1)) p q).natAbs ≤ 1148 →
   |qC Yp p q| ≤ |qC (by omega : 3 ≤ n') WH (W2 q)| + J) ∧
  (1148 < (jw (2 * (n - 1)) p q).natAbs →
   |qC Yp p q| ≤ 85 * (25 / 49 : ℝ) ^ (jw (2 * (n - 1)) p q).natAbs))
 (XZ : Set.InjOn W2 sw) :
 let r := 2 * (n - 1)
 (∀ W1 : ℤ, (W1 = 1 ∨ W1 = -1) →
  ∑ q ∈ sw, |qC Yp p q| * (69 / 50 : ℝ) ^ (W1 * jw r p q) ≤ 742 / 1000) ∧
 (∑ q ∈ sw.filter (· < p), |qC Yp p q| ≤ 3165 / 10000) ∧
 (∑ q ∈ sw.filter (p < ·), |qC Yp p q| ≤ 475 / 10000) ∧
 (∑ q ∈ sw.filter (p ≤ ·), |qC Yp p q| ≤ 3165 / 10000) ∧
 (∑ q ∈ sw.filter (fun q => q.1 + 1 < p.1), |qC Yp p q| ≤ 475 / 10000) := by
 intro r;have _:=hn;have UA : 3 ≤ n':=by omega
 obtain ⟨_,BN,yT,Ur,U7,U8⟩:=wZ CM WH hp₀1 hp₀2;dsimp only at BN yT Ur U7 U8
 have Z3 : ∑ _ ∈ sw.filter (fun q=>(jw r p q).natAbs≤1148),
  J*(69/50:ℝ)^(1148:ℕ)≤1/10000:=by
  have AX : (sw.filter fun q=>(jw r p q).natAbs≤1148).card≤1149 :=
   (xj (fun q : Fin r=>(jw r p q+1148).toNat/2)
    (fun q hq=>mem_range.mpr (by
     rcases m_ hq with ⟨g1,g2⟩;dsimp only;rw[wn q g1] at g2 ⊢;omega))
    (fun a ha b hb he=>f_ (by
     rcases m_ ha with ⟨a1,a2⟩;rcases m_ hb with ⟨b1,b2⟩;dsimp only at he
     rw[wn a a1] at a2 he;rw[wn b b1] at b2 he;omega))).trans
    (card_range _).le
  rw[xy];refine (mul_le_mul (Nat.cast_le.mpr AX)
   (d_ hδ (P_ (by norm_num) _))
   (l_ hδ0 (P_ (by norm_num) _)) (by norm_num)).trans ?_
  have h1 : (1/2:ℝ)^574*(69/50:ℝ)^1148=(4761/5000:ℝ)^574:=by
   rw[show (1148:ℕ)=2*574 by omega,pow_mul,← mul_pow];norm_num
  have G8 : (4761/5000:ℝ)^20≤1/2:=by
   rw[show (20:ℕ)=5*4 by omega,pow_mul];exact (K_ (P_ (by norm_num) _)
     (by norm_num : (4761/5000:ℝ)^5≤4/5) 4).trans (by norm_num)
  have h2 : (4761/5000:ℝ)^574≤(1/2:ℝ)^28 :=
   (x_ (by norm_num) (by norm_num) (show 20*28≤574 by omega)).trans
     (by rw[pow_mul];exact K_ (P_ (by norm_num) _) G8 28)
  rw[mul_assoc (8:ℝ),h1];exact (a_ (a_ h2 (by norm_num))
    (by norm_num)).trans (by norm_num)
 have KO : ∑ q ∈ sw.filter (fun q => ¬(jw r p q).natAbs≤1148),
  85*(69/98:ℝ)^(jw r p q).natAbs≤1/10000:=by
  set Y1:=sw.filter fun q => ¬(jw r p q).natAbs≤1148;let fF (q : Fin r):ℕ × Bool :=
   ((jw r p q).natAbs-1149,if 0 ≤ jw r p q then true else false)
  have DH : Set.InjOn fF Y1:=fun a ha b hb he=>f_ (by
   rcases m_ ha with ⟨a1,a2⟩;rcases m_ hb with ⟨b1,b2⟩
   have e1:=c_ fst he;have e2:=c_ snd he;dsimp only[fF] at e1 e2
   have e3 : 0 ≤ jw r p a ↔ 0 ≤ jw r p b:=by
    by_cases ga : 0 ≤ jw r p a<;>by_cases gb : 0 ≤ jw r p b <;>
     simp only[ga,gb,↓reduceIte] at e2 ⊢
    exacts [Bool.noConfusion e2,Bool.noConfusion e2]
   rw[wn a a1] at a2 e1 e3;rw[wn b b1] at b2 e1 e3;omega)
  have VL : ∑ q ∈ Y1,85*(69/98:ℝ)^(jw r p q).natAbs =
   85*(69/98:ℝ)^1149 * ∑ q ∈ Y1,(69/98:ℝ)^(fF q).1:=by
   rw[mul_sum];refine C_ fun q hq=>?_
   have:=(m_ hq).2
   rw[mul_assoc,← pow_add,show 1149+(fF q).1=(jw r p q).natAbs by dsimp[fF];omega]
  rw[VL,← sum_image (f:=fun kb:ℕ × Bool=>(69/98:ℝ) ^ kb.1) DH]
  have Gv : ∑ kb ∈ range (4*n) ×ˢ (univ : Finset Bool),
   (69/98:ℝ) ^ kb.1≤2*(98/29:ℝ):=by
   rw[sum_product];simp only[sum_const,card_univ, Fintype.card_bool,nsmul_eq_mul,← mul_sum]
   have hs:=(xe (by norm_num : (0:ℝ)≤69/98)
     (by norm_num)).sum_le_tsum (range (4*n)) fun _ _=>by positivity
   rw[xf (by norm_num) (by norm_num)] at hs;linarith
  have Fd:=(sum_le_sum_of_subset_of_nonneg (s:=Y1.image fF) (fun kb Do=>by
   rcases i_ Do with ⟨q,hq,rfl⟩;exact mem_product.mpr ⟨mem_range.mpr (by
    have ap:=Fin.is_lt p;have aq:=Fin.is_lt q;rcases m_ hq with ⟨UG,_⟩
    dsimp only[fF,r] at *;rw[wn q UG];omega), w_ _⟩) fun _ _ _=>by positivity).trans Gv
  have VK : (69/98:ℝ)^1149≤(1/2:ℝ)^25 :=
   (x_ (by norm_num) (by norm_num) (show 2*25≤1149 by omega)).trans
     (by rw[pow_mul];exact K_ (P_ (by norm_num) _) (by norm_num) 25)
  exact (mul_le_mul (a_ VK (by norm_num)) Fd
    (sum_nonneg fun _ _=>P_ (by norm_num) _)
    (l_ (by norm_num) (P_ (by norm_num) _))).trans (by norm_num)
 have UB : ∀ (P : Fin r → Prop) [DecidablePred P]
  (Q : Fin (2*(n' - 1)) → Prop) [DecidablePred Q] {c d : ℝ}, (∀ q ∈ sw,P q → Q (W2 q)) →
  ∑ q' ∈ (u_ fun q : Fin (2*(n' - 1))=>2*q.1+1 < n' - 1).filter Q,
   |qC UA WH q'| ≤ c → c+2/10000 ≤ d →
  ∑ q ∈ sw.filter P,|qC Yp p q| ≤ d:=fun P _ Q _ {c _} HB HC AX=>by
  rw[← xh (sw.filter P)
   (fun q=>(jw r p q).natAbs≤1148)]
  have h1 : ∑ q ∈ (sw.filter P).filter (fun q=>(jw r p q).natAbs≤1148),
   |qC Yp p q| ≤ c+1/10000:=by
   refine (L_ fun q hq=>(Yv q (m_
    (m_ hq).1).1).2.2.1 (m_ hq).2).trans ?_
   rw[qc];have a1 : ∑ q ∈ (sw.filter P).filter (fun q=>(jw r p q).natAbs≤1148),
    |qC UA WH (W2 q)| ≤ c:=by
    rw[← sum_image (f:=fun q' => |qC UA WH q'|) fun a ha b hb=>XZ
     (m_ (m_ ha).1).1
     (m_ (m_ hb).1).1]
    refine (sum_le_sum_of_subset_of_nonneg (fun q' Ad=>?_)
     fun _ _ _=>N_ _).trans HC
    rcases i_ Ad with ⟨q,hq,rfl⟩;rcases m_ (m_ hq).1 with ⟨g1,g2⟩
    exact n_ ⟨n_ ⟨w_ _,(Yv q g1).1⟩, HB q g1 g2⟩
   have a2:=((L_ (s:=(sw.filter P).filter fun q =>
    (jw r p q).natAbs≤1148) fun _ _=>le_mul_of_one_le_right hδ0
    (one_le_pow₀ (by norm_num : (1:ℝ)≤69/50))).trans
    (sum_le_sum_of_subset_of_nonneg (fun q hq=>n_
     ⟨(m_ (m_ hq).1).1,(m_ hq).2⟩)
     fun _ _ _=>by positivity)).trans Z3
   linarith
  have h2 : ∑ q ∈ (sw.filter P).filter (fun q => ¬(jw r p q).natAbs≤1148),
   |qC Yp p q| ≤ 1/10000 :=
   ((L_ fun q hq=>((Yv q (m_ (m_ hq).1).1).2.2.2
    (by have:=(m_ hq).2;dsimp only[r] at this;omega)).trans
    (a_ (K_ (by norm_num)
     (by norm_num : (25/49:ℝ)≤69/98) _) (by norm_num))).trans
   (sum_le_sum_of_subset_of_nonneg (fun q hq=>n_
    ⟨(m_ (m_ hq).1).1,(m_ hq).2⟩)
    fun _ _ _=>by positivity)).trans KO
  exact (add_le_add h1 h2).trans
   ((H_ (show c+1/10000+1/10000=c+2/10000 by ring)).trans AX)
 have B1 : ∀ {q : Fin r},q ∈ sw →
  2*((W2 q).1:ℤ)+2 - (2*WH.1+1) = ε * (2*(q.1:ℤ)+1 - 2*p.1) :=
  fun hq=>(Yv _ hq).2.1
 refine ⟨fun W1 Yt=>?_,?_,?_,?_,?_⟩
 · have hsg' : W1 * ε = 1∨W1 * ε = -1:=by
     rcases Yt with rfl|rfl<;>rcases hε with rfl|rfl<;>norm_num
   have DK : ∀ z:ℤ,(69/50:ℝ)^(W1*z)≤(69/50:ℝ) ^ z.natAbs:=fun z=>by
     rw[← qe];refine zpow_le_zpow_right₀ (by norm_num) ?_
     rcases Yt with rfl|rfl<;>omega
   rw[← xh sw (fun q=>(jw r p q).natAbs≤1148)]
   have w1 : ∑ q ∈ sw.filter (fun q=>(jw r p q).natAbs≤1148),
       |qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤7416/10000:=by
     refine (L_ fun q hq=>d_
       ((Yv q (m_ hq).1).2.2.1 (m_ hq).2)
       (Z_ (by norm_num) _)).trans ?_
     simp only[add_mul,qc];have b1 : ∑ q ∈ sw.filter (fun q=>(jw r p q).natAbs≤1148),
         |qC UA WH (W2 q)| * (69/50:ℝ)^(W1*jw r p q)≤7415/10000:=by
       rw[C_ fun q hq=>by
           have g1:=(m_ hq).1;change _ = |qC UA WH (W2 q)| * (69/50:ℝ) ^
             ((W1 * ε)*(2*((W2 q).1:ℤ)+2 - (2*WH.1+1)))
           rw[(Yv q g1).2.1,wn q g1];congr 2;rcases hε with rfl|rfl<;>ring,
         ← sum_image (f:=fun q' => |qC UA WH q'| *
             (69/50:ℝ)^((W1 * ε)*(2*(q'.1:ℤ)+2 - (2*WH.1+1))))
           fun a ha b hb=>XZ (m_ ha).1 (m_ hb).1]
       exact (sum_le_sum_of_subset_of_nonneg (fun q' Ad=>by
         rcases i_ Ad with ⟨q,hq,rfl⟩;exact n_ ⟨w_ _,(Yv q (m_ hq).1).1⟩)
         fun _ _ _=>l_ (N_ _) (Z_ (by norm_num) _)).trans
         (BN (W1 * ε) hsg')
     have b2:=(L_ (s:=sw.filter fun q=>(jw r p q).natAbs≤1148)
       fun q hq=>a_ ((DK _).trans (pow_le_pow_right₀ (by norm_num) (m_ hq).2))
         hδ0).trans Z3
     linarith
   have w2:=(L_ (s:=sw.filter fun q => ¬(jw r p q).natAbs≤1148)
     fun q hq=>(mul_le_mul ((Yv q (m_ hq).1).2.2.2
       (by have:=(m_ hq).2;dsimp only[r] at this;omega)) (DK _)
       (Z_ (by norm_num) _) (by positivity)).trans (H_ (by
         rw[mul_assoc,← mul_pow, show (25/49:ℝ)*(69/50)=69/98 by norm_num]))).trans KO
   linarith
 · rcases hε with rfl|rfl <;>
     [exact UB _ _ (fun _ h g=>by have:=B1 h;have:=Fin.lt_def.mp g;omega) yT
       (by norm_num);
      exact UB _ _ (fun _ h g=>by have:=B1 h;have:=Fin.lt_def.mp g;omega) Ur
       (by norm_num)]
 · rcases hε with rfl|rfl <;>
     [exact UB _ _ (fun _ h g=>by have:=B1 h;have:=Fin.lt_def.mp g;omega) U8
       (by norm_num);
      exact UB _ _ (fun _ h g=>by have:=B1 h;have:=Fin.lt_def.mp g;omega) U7
       (by norm_num)]
 · rcases hε with rfl|rfl <;>
     [exact UB _ _ (fun _ h g=>by have:=B1 h;have:=Fin.le_def.mp g;omega) Ur
       (by norm_num);
      exact UB _ _ (fun _ h g=>by have:=B1 h;have:=Fin.le_def.mp g;omega) yT
       (by norm_num)]
 · rcases hε with rfl|rfl<;>[exact UB _ _ (fun _ h g=>by have:=B1 h;omega) U7 (by norm_num);
      exact UB _ _ (fun _ h g=>by have:=B1 h;omega) U8 (by norm_num)]
private lemma w5 {n : ℕ} (hn : 2400 ≤ n) (Yp : 3 ≤ n) :
 let r := 2 * (n - 1);let qO (p : Fin r) : ℕ := (2 * p.1) / (n - 1)
 let qM (q : Fin r) : ℕ := (2 * q.1 + 1) / (n - 1)
 ∀ s : ℕ, s < 4 → ∀ (p q : Fin r), qO p = s → qM q = s →
  1152 ≤ (2 * p.1) % (n - 1) → (2 * p.1) % (n - 1) + 1152 ≤ n - 1 →
  ((2 * (q.1 : ℤ) + 1) - 2 * (p.1 : ℤ)).natAbs = 1 →
  (25 / 96 : ℝ) ≤ (if s < 2 then -1 else 1) * qC Yp p q := by
 intro r qO qM;let N:=4*(n-1);have jL : ∀ s:ℕ,s<3 →
  (∀ WH WL : Fin r,qO WH=s → qM WL=s →
   1148+s≤(2*WH.1) % (n-1) → (2*WH.1) % (n-1)+1148+s < n-1 →
   ((2*(WL.1:ℤ)+1) - 2*(WH.1:ℤ)).natAbs=1 →
   (25/96:ℝ)≤(if s<2 then -1 else 1)*qC Yp WH WL) →
  ∀ p q : Fin r,qO p=s+1 → qM q=s+1 →
   1149+s≤(2*p.1) % (n-1) → (2*p.1) % (n-1)+1149+s < n-1 →
   ((2*(q.1:ℤ)+1) - 2*(p.1:ℤ)).natAbs=1 →
   (25/96:ℝ)≤(if s+1<2 then -1 else 1)*qC Yp p q:=by
  intro s hs ih p q UN U3 AE AT A3;have dp:=h_ (2*p.1) (n-1);have dq:=h_ (2*q.1+1) (n-1)
  set rp:=(2*p.1) % (n-1);set rq:=(2*q.1+1) % (n-1)
  have Ex:=k_ (2*p.1) (z_ n (by omega));have AM:=k_ (2*q.1+1) (z_ n (by omega))
  dsimp only[qO,qM] at UN U3;have yw : ((rq:ℤ) - (rp:ℤ)).natAbs=1:=by
   rw[UN] at dp;rw[U3] at dq
   generalize (n - 1) * (s + 1) = z at dp dq;omega
  let Vi:=s*(n-1)+rp;let Vj:=s*(n-1)+rq
  have EX : Vi+(n-1)=2*p.1:=by dsimp only[Vi];rw[UN] at dp;linarith
  have E6 : Vj+(n-1)=2*q.1+1:=by dsimp only[Vj];rw[U3] at dq;linarith
  have ZB : (Vi+(n-1)) % N=2*p.1:=by
   rw[EX,o_ (by have:=p.2;dsimp[r,N] at *;omega)]
  have Xt : (Vj+(n-1)) % N=2*q.1+1:=by
   rw[E6,o_ (by have:=q.2;dsimp[r,N] at *;omega)]
  have XN : ∀ x:ℕ,x < n-1 →
   (s*(n-1)+x)/(n-1)=s∧(s*(n-1)+x) % (n-1)=x:=fun x hx =>
   ⟨by rw[mul_comm,mul_add_div (by omega),div_eq_zero_iff.mpr (B_ hx), add_zero],
    by rw[mul_comm,mul_add_mod,o_ hx]⟩
  have Jg : ∀ z < n-1,s*(n-1)+z < N:=fun z _=>by
   have : s*(n-1)≤2*(n-1):=M_ _ (by omega);omega
  have X7 : ∀ (x y:ℕ) (hx : x < n-1) (hy : y < n-1), ((y:ℤ) - (x:ℤ)).natAbs=1 →
   qY (q1 Yp ⟨s*(n-1)+x,Jg x hx⟩)*qY (q1 Yp ⟨s*(n-1)+y,Jg y hy⟩) =
    (if s=1 then -1 else 1):=fun x y hx hy UX=>by
   have Er : ∀ (z:ℕ) (hz : z < n-1), qY (q1 Yp ⟨s*(n-1)+z,Jg z hz⟩) =
    if s=0 then 1 else if s=1 then (-1:ℝ)^(z+1) else (-1:ℝ)^(n-1) :=
    fun z hz=>by
     rcases show s=0∨s=1∨s=2 by omega with rfl|rfl|rfl<;>dsimp only[qY,q1,qB]
     · rw[dif_pos (show 0*(n-1)+z < n-1 by omega)]
       simp only[za,↓reduceIte];norm_num
     · rw[dif_neg (show ¬1*(n-1)+z < n-1 by omega),
           dif_pos (show 1*(n-1)+z<2*(n-1) by omega)]
       simp only[val_zero,show ¬(0=3) by omega,show ¬(1=0) by omega,↓reduceIte,
         mul_one,show 1*(n-1)+z - (n-1)=z by omega]
     · rw[dif_neg (show ¬2*(n-1)+z < n-1 by omega),
           dif_neg (show ¬2*(n-1)+z<2*(n-1) by omega),
           dif_pos (show 2*(n-1)+z<3*(n-1) by omega)]
       simp only[val_one,show ¬(1=3) by omega,show ¬(2=0) by omega,
         show ¬(2=1) by omega,↓reduceIte,mul_one]
   rw[Er x hx,Er y hy];rcases show s=0∨s=1∨s=2 by omega with rfl|rfl|rfl
   · norm_num
   · simp only[show ¬(1=0) by omega,↓reduceIte]
     rcases show y=x+1∨x=y+1 by omega with rfl|rfl
     · rw[pow_succ (-1:ℝ) (x+1),← mul_assoc,zc];norm_num
     · rw[pow_succ (-1:ℝ) (y+1),mul_comm ((-1:ℝ)^(y+1)),mul_assoc,zc];norm_num
   · simp only[show ¬(2=0) by omega,show ¬(2=1) by omega,↓reduceIte]
     exact zc (n-1)
  have E3 : s*(n-1)≤2*(n-1):=M_ _ (by omega)
  have yz : ∀ (WH WL : Fin r) (x y:ℕ) (hx : x < n-1) (hy : y < n-1),
   1148+s ≤ x → x+1148+s < n-1 → ((y:ℤ) - (x:ℤ)).natAbs=1 →
   2*WH.1=s*(n-1)+x → 2*WL.1+1=s*(n-1)+y →
   qC Yp p q=qY (qT Yp WH).1.1*qY (qJ Yp WL).1.1*qC Yp WH WL →
   (25/96:ℝ)≤(if s+1<2 then -1 else 1)*qC Yp p q:=by
   intro WH WL x y hx hy bx1 bx2 UX ep eq BX
   have h0:=ih WH WL (by dsimp[qO];rw[ep];exact (XN x hx).1)
     (by dsimp[qM];rw[eq];exact (XN y hy).1)
     (by rw[ep,(XN x hx).2];exact bx1) (by rw[ep,(XN x hx).2];exact bx2)
     (by rw[show 2*(WL.1:ℤ)+1 = ↑(s*(n-1)+y) by exact_mod_cast eq,
             show 2*(WH.1:ℤ) = ↑(s*(n-1)+x) by exact_mod_cast ep];omega)
   have hg : qY (qT Yp WH).1.1*qY (qJ Yp WL).1.1 =
    if s=1 then -1 else 1:=by
    simpa only[qT,qJ,ep,eq] using X7 x y hx hy UX
   rw[BX,hg]
   rcases show s=0∨s=1∨s=2 by omega with rfl|rfl|rfl<;>norm_num at h0 ⊢ <;>
     linarith
  by_cases UT : n % 2=1
  · have hsn : (s*(n-1)) % 2=0:=by
      rw[mul_mod,show (n-1) % 2=0 by omega,mul_zero,zero_mod]
    let WH : Fin r:=⟨Vi/2,by dsimp[Vi,r];omega⟩
    let WL : Fin r:=⟨Vj/2,by dsimp[Vj,r];omega⟩
    have e1 : 2*WH.1=Vi:=by dsimp[WH];omega
    have e2 : 2*WL.1+1=Vj:=by dsimp[WL];omega
    refine yz WH WL rp rq Ex AM (by omega) (by omega) yw e1 e2 ?_
    have hr:=kG Yp WH WL;rw[if_pos UT] at hr;rw[← hr]
    exact congrArg₂ (qC Yp) (f_ (by dsimp only;rw[e1,ZB];omega))
      (f_ (by dsimp only;rw[e2,Xt];omega))
  · have hsn : (s*(n-1)) % 2=s % 2:=by
      rcases show s=0∨s=1∨s=2 by omega with rfl|rfl|rfl<;>omega
    let WH : Fin r:=⟨Vj/2,by dsimp[Vj,r];omega⟩
    let WL : Fin r:=⟨Vi/2,by dsimp[Vi,r];omega⟩
    have e1 : 2*WL.1+1=Vi:=by dsimp[WL];omega
    have e2 : 2*WH.1=Vj:=by dsimp[WH];omega
    refine yz WH WL rq rp AM Ex (by omega) (by omega) (by omega) e2 e1 ?_
    have hr:=kG Yp WH WL;rw[if_neg UT] at hr;rw[← hr]
    exact congrArg₂ (qC Yp) (f_ (by dsimp only;rw[e1,ZB];omega))
      (f_ (by dsimp only;rw[e2,Xt];omega))
 have Be : ∀ WH WL : Fin r,qO WH=0 → qM WL=0 →
  1148≤(2*WH.1) % (n-1) → (2*WH.1) % (n-1)+1148 < n-1 →
  ((2*(WL.1:ℤ)+1) - 2*(WH.1:ℤ)).natAbs=1 →
  (25/96:ℝ)≤(if (0:ℕ)<2 then -1 else 1)*qC Yp WH WL:=by
  intro WH WL h1 h2 b1 b2 A3;dsimp only[qO,qM] at h1 h2;have lp : 2*WH.1 < n - 1:=by
   have:=h_ (2*WH.1) (n-1);rw[h1,mul_zero,zero_add] at this
   exact this▸k_ _ (z_ n (by omega))
  have lq : 2*WL.1+1 < n - 1:=by
   have:=h_ (2*WL.1+1) (n-1);rw[h2,mul_zero,zero_add] at this
   exact this▸k_ _ (z_ n (by omega))
  rw[o_ lp] at b1 b2;simpa using ((wZ hn WH b1 b2).1 WL
   ((xz lq)) (by dsimp only;omega)).1
 intro s hs p q UN U3 b1 b2 A3;rcases zb s (by omega) with rfl|rfl|rfl|rfl
 · exact Be p q UN U3 (by omega) (by omega) A3
 · exact jL 0 (by omega) (fun a b c d e f=>Be a b c d (by omega) (by omega))
     p q UN U3 (by omega) (by omega) A3
 · exact jL 1 (by omega)
     (jL 0 (by omega) (fun a b c d e f=>Be a b c d (by omega) (by omega)))
     p q UN U3 (by omega) (by omega) A3
 · exact jL 2 (by omega)
     (jL 1 (by omega)
       (jL 0 (by omega) (fun a b c d e f=>Be a b c d (by omega) (by omega))))
     p q UN U3 (by omega) (by omega) A3
private lemma w6 {n : ℕ} (Yp : 3 ≤ n) :
 let r := 2 * (n - 1); let N := 4 * (n - 1)
 ∀ (m : ℕ) (p q : Fin r),
  let k₁' := (2 * p.1 + m * (n - 1)) % N;let k₂' := (2 * q.1 + 1 + m * (n - 1)) % N
  if (m * (n - 1)) % 2 = 0 then
   |qC Yp ⟨k₁' / 2, by have : k₁' < N := k_ _ (by omega); omega⟩ ⟨k₂' / 2,
     by have : k₂' < N:=k_ _ (by omega);omega⟩| = |qC Yp p q|
  else
   |qC Yp ⟨k₂' / 2,by have : k₂' < N:=k_ _ (by omega);omega⟩ ⟨k₁' / 2,
     by have : k₁' < N:=k_ _ (by omega);omega⟩| = |qC Yp p q|:=by
 intro r N;have yY : ∀ c : qB n,|qY c| = 1:=fun c=>by
  have h:=jD c;rw[← sq,sq_eq_one_iff] at h;rcases h with h|h<;>(rw[h];norm_num)
 intro m;induction m with
 | zero =>
  intro p q;simp only[zero_mul,zero_mod,add_zero,↓reduceIte];exact c_ abs (congrArg₂ (qC Yp)
   (f_ (by dsimp;rw[o_ (by have:=p.2;omega)];omega))
   (f_ (by dsimp;rw[o_ (by have:=q.2;omega)];omega)))
 | succ m ih =>
  intro p q;set Vi:=(2*p.1+m*(n-1)) % N;set Vj:=(2*q.1+1+m*(n-1)) % N
  have Gh : Vi < N:=k_ _ (by omega)
  have Gd : Vj < N:=k_ _ (by omega)
  have QU : 2 ∣ N:=⟨2*(n-1),by dsimp[N];ring⟩
  have wz : ∀ x,(x+(m+1)*(n-1)) % N=((x+m*(n-1)) % N+(n-1)) % N :=
   fun x=>by rw[mod_add_mod,add_assoc,
     show m*(n-1)+(n-1)=(m+1)*(n-1) by ring]
  have B4:=ih p q;have Qm : (m+1)*(n-1)=m*(n-1)+(n-1):=by ring
  by_cases U9 : (m*(n-1)) % 2=0
  · rw[if_pos U9] at B4
    have e1 : Vi % 2=0:=by dsimp[Vi];rw[mod_mod_of_dvd _ QU];omega
    have e2 : Vj % 2=1:=by dsimp[Vj];rw[mod_mod_of_dvd _ QU];omega
    have hr:=kG Yp ⟨Vi/2,by omega⟩ ⟨Vj/2,by omega⟩;have r1 : 2*(Vi/2)=Vi:=by omega
    have r2 : 2*(Vj/2)+1=Vj:=by omega
    by_cases UT : n % 2=1
    · rw[if_pos UT] at hr;replace hr:=c_ abs hr
      rw[abs_mul,abs_mul,yY,yY,one_mul,one_mul] at hr;rw[if_pos (by rw[Qm];omega)]
      exact (c_ abs (congrArg₂ (qC Yp)
        (f_ (by dsimp only;rw[wz,r1]))
        (f_ (by dsimp only;rw[wz,r2])))).trans (hr.trans B4)
    · rw[if_neg UT] at hr;replace hr:=c_ abs hr
      rw[abs_mul,abs_mul,yY,yY,one_mul,one_mul] at hr;rw[if_neg (by rw[Qm];omega)]
      exact (c_ abs (congrArg₂ (qC Yp)
        (f_ (by dsimp only;rw[wz,r2]))
        (f_ (by dsimp only;rw[wz,r1])))).trans (hr.trans B4)
  · rw[if_neg U9] at B4
    have e1 : Vi % 2=1:=by dsimp[Vi];rw[mod_mod_of_dvd _ QU];omega
    have e2 : Vj % 2=0:=by dsimp[Vj];rw[mod_mod_of_dvd _ QU];omega
    have Ys : n % 2≠1:=by
      intro ho;apply U9;rw[mul_mod,show (n-1) % 2=0 by omega,mul_zero,zero_mod]
    have hr:=kG Yp ⟨Vj/2,by omega⟩ ⟨Vi/2,by omega⟩;rw[if_neg Ys] at hr;replace hr:=c_ abs hr
    rw[abs_mul,abs_mul,yY,yY,one_mul,one_mul] at hr;have r1 : 2*(Vi/2)+1=Vi:=by omega
    have r2 : 2*(Vj/2)=Vj:=by omega
    rw[if_pos (by rw[Qm];omega)]
    exact (c_ abs (congrArg₂ (qC Yp)
      (f_ (by dsimp only;rw[wz,r1]))
      (f_ (by dsimp only;rw[wz,r2])))).trans (hr.trans B4)
private lemma w7 {n : ℕ} (Yp : 3 ≤ n) (a b : xo n)
 (ha : 2 * a.1 < n - 1) (hb : 2 * b.1 + 1 < n - 1) (k : ℕ)
 (hk : (2 * (b.1 : ℤ) + 1 - 2 * a.1).natAbs = k) :
 |qC Yp a b| ≤ 85 * (25 / 49 : ℝ) ^ k := by
 have up : (qT Yp a).1.1.1.1.1=2*a.1+1:=by
  dsimp only[qT,q1,qB];rw[dif_pos ha]
 have uq : (qJ Yp b).1.1.1.1.1=2*b.1+2:=by
  dsimp only[qJ,q1,qB];rw[dif_pos hb]
 have vp : (qT Yp a).1.1.1.2.1.1=1:=by dsimp only[qT,q1,qB];rw[dif_pos ha]
 have vq : (qJ Yp b).1.1.1.2.1.1=1:=by dsimp only[qJ,q1,qB];rw[dif_pos hb]
 have hd:=(kF Yp a b).1;rw[up,uq,show ((qT Yp a).1.1.1.2.1:ℤ)=(1:ℕ) from c_ Nat.cast vp,
  show ((qJ Yp b).1.1.1.2.1:ℤ)=(1:ℕ) from c_ Nat.cast vq,
  sub_self,Int.natAbs_zero,Nat.max_zero,
  show (((2*b.1+2:ℕ):ℤ) - ((2*a.1+1:ℕ):ℤ)).natAbs=k by omega] at hd
 exact hd
private lemma w8 {n : ℕ} (hn : 2400 ≤ n) (Yp : 3 ≤ n) :
 let r := 2 * (n - 1); let G := xW n;let qO (p : Fin r) : ℕ := (2 * p.1) / (n - 1)
 let qM (q : Fin r) : ℕ := (2 * q.1 + 1) / (n - 1)
 ∀ p ∈ G,
  let sw := u_ fun q : Fin r => qM q = qO p
  ((25 / 96 : ℝ) ≤ zQ p * qC Yp p p) ∧
  (∀ UC : 0 < p.1, (25 / 96 : ℝ) ≤ zQ p * qC Yp p ⟨p.1 - 1, by omega⟩) ∧
  (∀ W1 : ℤ, (W1 = 1 ∨ W1 = -1) →
   ∑ q ∈ sw, |qC Yp p q| * (69 / 50 : ℝ) ^ (W1 * jw r p q) ≤ 742 / 1000) ∧
  (∑ q ∈ sw.filter (· < p), |qC Yp p q| ≤ 3165 / 10000) ∧
  (∑ q ∈ sw.filter (p < ·), |qC Yp p q| ≤ 475 / 10000) ∧
  (∑ q ∈ sw.filter (p ≤ ·), |qC Yp p q| ≤ 3165 / 10000) ∧
  (∑ q ∈ sw.filter (fun q => q.1 + 1 < p.1), |qC Yp p q| ≤ 475 / 10000) := by
 intro r G qO qM;let N:=4*(n-1);have yK : ∀ {WM WN : Fin r},qM WM=qM WN →
  (2*WM.1+1) % (n-1)=(2*WN.1+1) % (n-1) → WM=WN:=fun {WM WN} hs hr =>
  f_ (by
   have d1:=h_ (2*WM.1+1) (n-1);have d2:=h_ (2*WN.1+1) (n-1)
   dsimp only[qM] at hs;rw[hs,hr] at d1;omega)
 have hrA:=w6 Yp;have hsN:=w5 hn Yp
 have Qv : ∀ p ∈ G,1152≤(2*p.1) % (n-1)∧(2*p.1) % (n-1)+1152 ≤ n-1 :=
  fun p hp=>(jR p).mp hp
 have z7 : ∀ p ∈ G,
  let sw:=u_ fun q : Fin r=>qM q=qO p
  ((25/96:ℝ) ≤ zQ p*qC Yp p p) ∧
  (∀ UC : 0 < p.1,(25/96:ℝ) ≤ zQ p*qC Yp p ⟨p.1-1,by omega⟩) ∧
  (∀ W1:ℤ,(W1=1∨W1 = -1) →
   ∑ q ∈ sw,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤742/1000) ∧
  (∑ q ∈ sw.filter (· < p),|qC Yp p q| ≤ 3165/10000) ∧
  (∑ q ∈ sw.filter (p < ·),|qC Yp p q| ≤ 475/10000) ∧
  (∑ q ∈ sw.filter (p ≤ ·),|qC Yp p q| ≤ 3165/10000) ∧
  (∑ q ∈ sw.filter (fun q=>q.1+1 < p.1),|qC Yp p q| ≤ 475/10000):=by
  intro p hp sw;obtain ⟨AE,AT⟩:=Qv p hp;set s:=qO p;set rp:=(2*p.1) % (n-1)
  have Un : s<4:=q_ (by have:=p.2;linarith)
  have AP : (n-1)*s+rp=2*p.1:=h_ (2*p.1) (n-1)
  have Q5 : qM p=s:=by
   dsimp only[qM];rw[show 2*p.1+1=(rp+1)+s*(n-1) by linarith, xa _ _ (by omega),
       div_eq_zero_iff.mpr (B_ (by omega)),zero_add]
  have XJ : ∀ UC : 0 < p.1,qM ⟨p.1-1,by omega⟩ = s:=fun UC=>by
    dsimp only[qM];rw[show 2*(p.1-1)+1=(rp-1)+s*(n-1) by
          rw[mul_comm] at AP;omega,
        xa _ _ (by omega), div_eq_zero_iff.mpr (B_ (by omega)),zero_add]
  have UE : (25/96:ℝ) ≤ zQ p*qC Yp p p:=hsN s Un p p rfl Q5 AE AT (by omega)
  have UR : ∀ UC : 0 < p.1, (25/96:ℝ) ≤ zQ p*qC Yp p ⟨p.1-1,by omega⟩:=fun UC =>
    hsN s Un p ⟨p.1-1,by omega⟩ rfl (XJ UC) AE AT (by dsimp;omega)
  have wn : ∀ q ∈ sw,jw r p q=2*(q.1:ℤ)+1 - 2*(p.1:ℤ):=fun q hq=>by
   have UG:=(m_ hq).2;have dp:=h_ (2*p.1) (n-1);have dq:=h_ (2*q.1+1) (n-1)
   have bp:=k_ (2*p.1) (z_ n (by omega));have bq:=k_ (2*q.1+1) (z_ n (by omega))
   dsimp only[qM,s,qO] at UG dp dq;rw[UG] at dq
   generalize (n - 1) * (2 * p.1 / (n - 1)) = z at dp dq
   generalize (2 * p.1) % (n - 1) = ap at dp bp
   generalize (2 * q.1 + 1) % (n - 1) = aq at dq bq
   dsimp only[jw,r];split_ifs<;>omega
  let m:ℕ:=(4-s) % 4
  have yb : ∀ x:ℕ,x/(n-1)=s → (x+m*(n-1)) % N=x % (n-1):=fun x hx=>by
   have HD:=h_ x (n-1);have hrx:=k_ x (z_ n (by omega))
   have he : x+m*(n-1)=x % (n-1)+((s+m)/4)*N:=by
    have : 4*((s+m)/4)=s+m:=by dsimp only[m];omega
    rw[hx] at HD;dsimp only[N]
    calc x + m * (n - 1) = x % (n - 1) + (s + m) * (n - 1):=by linarith
      _ = x % (n - 1) + (4 * ((s + m) / 4)) * (n - 1):=by rw[this]
      _ = _:=by ring
   rw[he,qz,o_ (by dsimp only[N];omega)]
  have Av:=yb (2*p.1) rfl;have ZN:=@w7 n Yp;have qpar : ∀ q : Fin r,qM q=s →
   ((2*q.1+1) % (n-1)) % 2=if (m*(n-1)) % 2=0 then 1 else 0:=fun q UG=>by
   have dq:=h_ (2*q.1+1) (n-1);dsimp only[qM] at UG;rw[UG] at dq
   change _=if ((4-s) % 4*(n-1)) % 2=0 then 1 else 0
   rcases zb s (by omega) with g|g|g|g <;>
     (rw[g] at dq ⊢;split_ifs with e<;>omega)
  refine ⟨UE,UR,?_⟩
  clear UE UR Q5 XJ hsN Qv;by_cases U9 : (m*(n-1)) % 2=0
  · have hrpe : rp % 2=0:=by
      dsimp only[m] at U9;rcases zb s (by omega) with h|h|h|h <;>
        (rw[h] at U9 AP;omega)
    let WH : Fin r:=⟨rp/2,by dsimp[r];omega⟩
    let W2 (q : Fin r) : Fin r:=⟨((2*q.1+1) % (n-1))/2,
      by have:=k_ (2*q.1+1) (z_ n (by omega));dsimp[r];omega⟩
    refine w4 hn Yp p sw wn n hn WH 1 W2 0
      (by dsimp[WH];omega) (by dsimp[WH];omega)
      (A_ rfl) le_rfl (l_ (by norm_num) (P_ (by norm_num) _))
      (fun q hq=>?_) (fun WM Vw WN Vx he=>?_)
    · have UG:=(m_ hq).2
      have AM:=k_ (2*q.1+1) (z_ n (by omega))
      have K0 : ((2*q.1+1) % (n-1)) % 2=1:=(qpar q UG).trans (if_pos U9)
      have ek : |qC Yp p q| = |qC Yp WH (W2 q)|:=by
        have z:=hrA m p q;dsimp only at z;rw[if_pos U9] at z
        exact z.symm.trans (c_ abs (congrArg₂ (qC Yp)
          (f_ (by dsimp only[WH,rp];rw[Av]))
          (f_ (by dsimp only[W2];rw[yb _ UG]))))
      clear hrA yb qpar;have Bo : (n-1)*s+(2*q.1+1) % (n-1)=2*q.1+1:=by
        have:=h_ (2*q.1+1) (n-1);dsimp only[qM] at UG;rwa [UG] at this
      have DU : 2*(q.1:ℤ)+1 - 2*p.1=(((2*q.1+1) % (n-1):ℕ):ℤ) - rp:=by
        have dp' : (n-1)*s+rp=2*p.1:=AP
        generalize (n - 1) * s = z at dp' Bo;omega
      refine ⟨by dsimp[W2];omega,by dsimp only[W2,WH];omega,
        fun _=>by rw[ek,add_zero],fun _=>by
          have UV:=ZN WH (W2 q) (by clear * - AT;dsimp only[WH];omega)
            (by clear * - AM K0;dsimp only[W2];omega) (jw (2*(n-1)) p q).natAbs
            (by have e0 : (jw (2*(n-1)) p q).natAbs =
                  ((((2*q.1+1) % (n-1):ℕ):ℤ)-rp).natAbs :=
                  c_ Int.natAbs ((wn q hq).trans DU)
                rw[e0];clear * - hrpe K0;dsimp only[WH,W2];omega)
          rwa [← ek] at UV⟩
    · have s1:=(m_ Vw).2;have s2:=(m_ Vx).2
      have o1:=(qpar WM s1).trans (if_pos U9);have o2:=(qpar WN s2).trans (if_pos U9)
      have:=xw he;dsimp only[W2] at this;exact yK (s1.trans s2.symm) (by omega)
  · have Ys : n % 2=0:=by
      by_contra g
      exact U9 (by rw[mul_mod,show (n-1) % 2=0 by omega,mul_zero,zero_mod])
    have ZQ : rp % 2=1:=by
      dsimp only[m] at U9;rcases zb s (by omega) with h|h|h|h <;>
        (rw[h] at U9 AP;omega)
    have UA : 3 ≤ n+1:=by omega
    let WH : Fin (2*(n+1-1)):=⟨(n-1-rp)/2,by omega⟩
    let W2 (q : Fin r) : Fin (2*(n+1-1)):=⟨(n-1 - (2*q.1+1) % (n-1))/2,by omega⟩
    refine w4 hn Yp p sw wn (n+1) (by omega) WH (-1) W2
      (8*(1/2:ℝ)^574) (by dsimp[WH];omega) (by dsimp[WH];omega) (B_ rfl)
      (l_ (by norm_num) (P_ (by norm_num) _)) le_rfl
      (fun q hq=>?_) (fun WM Vw WN Vx he=>?_)
    · have UG:=(m_ hq).2
      have AM:=k_ (2*q.1+1) (z_ n (by omega))
      have KN : ((2*q.1+1) % (n-1)) % 2=0:=(qpar q UG).trans (if_neg U9)
      let WI : Fin r:=⟨((2*q.1+1) % (n-1))/2,by dsimp only[r];omega⟩
      let WM : Fin r:=⟨rp/2,by dsimp only[r];omega⟩
      have ek : |qC Yp p q| = |qC Yp WI WM|:=by
        have z:=hrA m p q;dsimp only at z;rw[if_neg U9] at z
        exact z.symm.trans (c_ abs (congrArg₂ (qC Yp)
          (f_ (by dsimp only[WI];rw[yb _ UG]))
          (f_ (by dsimp only[WM,rp];rw[Av]))))
      clear hrA yb qpar
      have DU : 2*(q.1:ℤ)+1 - 2*p.1=(((2*q.1+1) % (n-1):ℕ):ℤ) - rp:=by
        have Bo:=h_ (2*q.1+1) (n-1);dsimp only[qM] at UG
        rw[UG] at Bo;have dp' : (n-1)*s+rp=2*p.1:=AP
        generalize (n - 1) * s = z at dp' Bo;omega
      refine ⟨by dsimp only[W2];omega,by dsimp only[W2,WH];omega,fun _=>?_, fun _=>by
          have UV:=ZN WI WM (by clear * - AM;dsimp only[WI];omega)
            (by clear * - AT ZQ;dsimp only[WM];omega) (jw (2*(n-1)) p q).natAbs
            (by have e0 : (jw (2*(n-1)) p q).natAbs =
                  ((((2*q.1+1) % (n-1):ℕ):ℤ)-rp).natAbs :=
                  c_ Int.natAbs ((wn q hq).trans DU)
                rw[e0];clear * - ZQ KN;dsimp only[WI,WM];omega)
          rwa [← ek] at UV⟩
      have ap1 : 2*WI.1 < n - 1:=by clear * - AM;dsimp only[WI];omega
      have aq1 : 2*WM.1+1+1152 ≤ n - 1:=by clear * - AT ZQ;dsimp only[WM];omega
      have A9:=vv hn WI WM ap1 aq1;have ep : WH.1=(n+1-2 - (2*WM.1+1))/2:=by
        clear * - ZQ AT;dsimp only[WH,WM];omega
      have eq' : (W2 q).1=(n+1-2 - 2*WI.1)/2:=by
        clear * - KN AM;dsimp only[W2,WI];omega
      have Fy : qC UA WH (W2 q) =
          qC UA ⟨WI.1,by clear * - ap1;omega⟩ ⟨WM.1,by clear * - aq1;omega⟩ :=
        (congrArg₂ (qC UA) (f_ ep) (f_ eq')).trans
          (vu UA (by clear * - Ys;omega) _ _
            (by dsimp only;clear * - ap1;omega) (by dsimp only;clear * - aq1;omega))
      rw[← Fy] at A9;rw[ek];have Ul:=abs_sub_abs_le_abs_sub (qC Yp WI WM) (qC UA WH (W2 q))
      generalize (1 / 2 : ℝ) ^ 574 = E at A9 ⊢;linarith
    · have s1:=(m_ Vw).2;have s2:=(m_ Vx).2
      have r1:=k_ (2*WM.1+1) (z_ n (by omega));have r2:=k_ (2*WN.1+1) (z_ n (by omega))
      have o1:=qpar WM s1;have o2:=qpar WN s2;rw[if_neg U9] at o1 o2
      have:=xw he;dsimp only[W2] at this;exact yK (s1.trans s2.symm) (by omega)
 exact z7
private lemma w9 {n : ℕ} (Yp : 3 ≤ n) (k : xn n) :
 (q1 Yp k).1.1.1 = (if k.1 / (n - 1) = 0 then k.1 % (n - 1) + 1
  else if k.1 / (n - 1) = 1 then n - 1
  else if k.1 / (n - 1) = 2 then n - 1 - k.1 % (n - 1) else 1) ∧
 (q1 Yp k).1.2.1.1 = (if k.1 / (n - 1) = 0 then 1
  else if k.1 / (n - 1) = 1 then k.1 % (n - 1) + 1
  else if k.1 / (n - 1) = 2 then n - 1 else n - 1 - k.1 % (n - 1)) := by
 have hk:=k.2;have hd:=h_ k.1 (n-1);rw[mul_comm] at hd;have hr:=k_ k.1 (z_ n (by omega))
 have AJ : k.1/(n-1)<4:=q_ (by linarith)
 dsimp only[q1,qB]
 generalize k.1 / (n - 1) = sk at hd AJ ⊢
 generalize k.1 % (n - 1) = tk at hd hr ⊢
 rcases (zb sk (by omega)) with rfl|rfl|rfl|rfl
 · rw[dif_pos (by omega)];exact ⟨by simp only[↓reduceIte];omega,rfl⟩
 · rw[dif_neg (by omega),dif_pos (by omega)]
   exact ⟨rfl,by simp only[Nat.reduceEqDiff,↓reduceIte];omega⟩
 · rw[dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
   exact ⟨by simp only[Nat.reduceEqDiff,↓reduceIte];omega,rfl⟩
 · rw[dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
   exact ⟨rfl,by simp only[Nat.reduceEqDiff,↓reduceIte];omega⟩
private lemma wa {α : Type*} [DecidableEq α] (A B : Finset α) {f : α → ℝ}
 (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
 rw[← Finset.sum_union_inter];exact le_add_of_nonneg_right (sum_nonneg fun x _=>hf x)
private lemma wc {n : ℕ} (hn : 2400 ≤ n) (Yp : 3 ≤ n) :
 let r := 2 * (n - 1);let qO (p : Fin r) : ℕ := (2 * p.1) / (n - 1)
 let qM (q : Fin r) : ℕ := (2 * q.1 + 1) / (n - 1)
 ∀ (p q : Fin r), qM q ≠ (qO p + 2) % 4 →
  let d1 := (((qJ Yp q).1.1.1.1.1 : ℤ) - (qT Yp p).1.1.1.1).natAbs +
   (((qJ Yp q).1.1.1.2.1 : ℤ) - (qT Yp p).1.1.1.2.1).natAbs
  (jw r p q).natAbs ≤ d1 + 1 ∧ (qM q = (qO p + 1) % 4 →
   d1 = (n - 2 - (2 * p.1) % (n - 1)) + (2 * q.1 + 1) % (n - 1)) ∧
  (qM q = (qO p + 3) % 4 → d1 = (2 * p.1) % (n - 1) + (n - 2 - (2 * q.1 + 1) % (n - 1))) := by
 intro r qO qM;have QO:=w9 Yp;have yS : ∀ p : Fin r,qO p<4 :=
  fun p=>q_ (by have:=p.2;dsimp only[r] at this;linarith)
 have yT : ∀ q : Fin r,qM q<4 :=
  fun q=>q_ (by have:=q.2;dsimp only[r] at this;linarith)
 intro p q UT d1;have UN : qO p<4:=yS p
 have U3 : qM q<4:=yT q
 have dp:=h_ (2*p.1) (n-1);have dq:=h_ (2*q.1+1) (n-1)
 have rp:=k_ (2*p.1) (z_ n (by omega));have rq:=k_ (2*q.1+1) (z_ n (by omega))
 have yV : (qM q=qO p →
  d1=((((2*q.1+1) % (n-1):ℕ):ℤ) - (((2*p.1) % (n-1):ℕ):ℤ)).natAbs) ∧
  (qM q=(qO p+1) % 4 → d1=(n-2 - (2*p.1) % (n-1))+(2*q.1+1) % (n-1)) ∧
  (qM q=(qO p+3) % 4 → d1=(2*p.1) % (n-1)+(n-2 - (2*q.1+1) % (n-1))):=by
  obtain ⟨pu,pv⟩:=QO ⟨2*p.1,by omega⟩;obtain ⟨qu,qv⟩:=QO ⟨2*q.1+1,by omega⟩
  dsimp only at pu pv qu qv;dsimp only[d1];rw[show (qT Yp p).1.1.1.1.1=_ from pu,
   show (qT Yp p).1.1.1.2.1.1=_ from pv, show (qJ Yp q).1.1.1.1.1=_ from qu,
   show (qJ Yp q).1.1.1.2.1.1=_ from qv]
  dsimp only[qO,qM] at UN ⊢
  generalize 2 * p.1 / (n - 1) = sp at UN ⊢;generalize (2 * q.1 + 1) / (n - 1) = sq
  generalize (2 * p.1) % (n - 1) = ap at rp ⊢;generalize (2 * q.1 + 1) % (n - 1) = aq at rq ⊢
  clear * - hn rp rq UN
  rcases (zb sp (by omega)) with rfl|rfl|rfl|rfl <;>
    refine ⟨fun h=>?_,fun h=>?_,fun h=>?_⟩ <;>
    (rw[h];simp only[Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte,
      sub_self,Int.natAbs_zero,add_zero,zero_add];omega)
 refine ⟨?_,yV.2.1,yV.2.2⟩
 have Qs : qM q=qO p∨qM q=(qO p+1) % 4∨qM q=(qO p+3) % 4:=by omega
 have Un : qO p=0∨qO p=1∨qO p=2∨qO p=3:=by omega
 dsimp only[jw,r];dsimp only[qO,qM] at Un UN U3 dp dq;rcases Qs with hc|hc|hc <;>
  [rw[yV.1 hc];rw[yV.2.1 hc];rw[yV.2.2 hc]] <;>
  (dsimp only[qO,qM] at hc;clear yV QO UT
   generalize (2 * p.1) % (n - 1) = ap at dp rp ⊢
   generalize (2 * q.1 + 1) % (n - 1) = aq at dq rq ⊢
   rcases Un with g|g|g|g <;>
    (rw[g] at dp hc;rw[hc] at dq
     split_ifs<;>omega))
private lemma we {n : ℕ} (hn : 2400 ≤ n) (Yp : 3 ≤ n) :
 let r := 2 * (n - 1); let G := xW n;let qO (p : Fin r) : ℕ := (2 * p.1) / (n - 1)
 let qM (q : Fin r) : ℕ := (2 * q.1 + 1) / (n - 1)
 (∀ p : Fin r, ∀ W1 : ℤ, (W1 = 1 ∨ W1 = -1) →
  let yh := u_ fun q : Fin r => qM q = (qO p + 2) % 4
  ∑ q ∈ yh, |qC Yp p q| * (69 / 50 : ℝ) ^ (W1 * jw r p q) ≤ 4 / 10000 ∧
  ∑ q ∈ yh, |qC Yp p q| ≤ 4 / 10000) ∧
 (∀ (p q : Fin r), qM q ≠ (qO p + 2) % 4 →
  let d1 := (((qJ Yp q).1.1.1.1.1 : ℤ) - (qT Yp p).1.1.1.1).natAbs +
   (((qJ Yp q).1.1.1.2.1 : ℤ) - (qT Yp p).1.1.1.2.1).natAbs
  (jw r p q).natAbs ≤ d1 + 1) ∧
 (∀ p : Fin r,
  let QB := u_ fun q : Fin r => qM q = (qO p + 1) % 4 ∨ qM q = (qO p + 3) % 4
  (p ∈ G → (∀ W1 : ℤ, (W1 = 1 ∨ W1 = -1) →
   ∑ q ∈ QB, |qC Yp p q| * (69 / 50 : ℝ) ^ (W1 * jw r p q) ≤ 2 / 1000) ∧
   ∑ q ∈ QB, |qC Yp p q| ≤ 1 / 10000) ∧
  (∀ W1 : ℤ, (W1 = 1 ∨ W1 = -1) →
   ∑ q ∈ QB, |qC Yp p q| * (69 / 50 : ℝ) ^ (W1 * jw r p q) ≤ 14000)) := by
 intro r G qO qM;have QO:=w9 Yp;have yK : ∀ {WM WN : Fin r},qM WM=qM WN →
  (2*WM.1+1) % (n-1)=(2*WN.1+1) % (n-1) → WM=WN:=fun {WM WN} hs hr =>
  f_ (by
   have d1:=h_ (2*WM.1+1) (n-1);have d2:=h_ (2*WN.1+1) (n-1)
   dsimp only[qM] at hs;rw[hs,hr] at d1;omega)
 have yS : ∀ p : Fin r,qO p<4 :=
  fun p=>q_ (by have:=p.2;dsimp only[r] at this;linarith)
 have yT : ∀ q : Fin r,qM q<4 :=
  fun q=>q_ (by have:=q.2;dsimp only[r] at this;linarith)
 have jK : ∀ p : Fin r,∀ W1:ℤ,(W1=1∨W1 = -1) →
  let yh:=u_ fun q : Fin r=>qM q=(qO p+2) % 4
  ∑ q ∈ yh,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤4/10000 ∧
  ∑ q ∈ yh,|qC Yp p q| ≤ 4/10000:=by
  intro p W1 Yt yh;have XY : ∀ q ∈ yh,
   n-2 ≤ max (((qJ Yp q).1.1.1.1.1:ℤ) - (qT Yp p).1.1.1.1).natAbs
    (((qJ Yp q).1.1.1.2.1:ℤ) - (qT Yp p).1.1.1.2.1).natAbs:=by
   intro q hq;have DM : qM q=(qO p+2) % 4:=(m_ hq).2
   have UN : qO p<4:=yS p
   have Ko:=k_ (2*p.1) (z_ n (by omega));have KQ:=k_ (2*q.1+1) (z_ n (by omega))
   obtain ⟨pu,pv⟩:=QO ⟨2*p.1,by omega⟩;obtain ⟨qu,qv⟩:=QO ⟨2*q.1+1,by omega⟩
   dsimp only at pu pv qu qv;rw[show (qT Yp p).1.1.1.1.1=_ from pu,
    show (qT Yp p).1.1.1.2.1.1=_ from pv, show (qJ Yp q).1.1.1.1.1=_ from qu,
    show (qJ Yp q).1.1.1.2.1.1=_ from qv]
   have Eh : 2*p.1/(n-1)<4:=UN
   dsimp only[qO,qM] at DM ⊢
   generalize 2 * p.1 / (n - 1) = sp at Eh DM ⊢
   generalize (2 * q.1 + 1) / (n - 1) = sq at DM ⊢
   generalize (2 * p.1) % (n - 1) = ap at Ko ⊢
   generalize (2 * q.1 + 1) % (n - 1) = aq at KQ ⊢
   rcases (zb sp (by omega)) with rfl|rfl|rfl|rfl <;>
     (simp only[DM,Nat.reduceAdd,Nat.reduceMod,Nat.reduceEqDiff,↓reduceIte];omega)
  have By : (yh.card:ℝ)≤(n:ℝ):=by
   exact_mod_cast (xj (s:=yh)
    (fun q : Fin r=>(2*q.1+1) % (n-1))
    (fun _ _=>mem_range.mpr (t_ (k_ _ (by omega)) (by omega)))
    fun _ Vw _ Vx=>yK ((m_ Vw).2.trans
     (m_ Vx).2.symm)).trans (card_range _).le
  have QG : (327:ℝ)*(n:ℝ)*(4761/4900:ℝ) ^ n≤4/10000:=by
   have E5 : (n:ℝ)*(4761/4900:ℝ) ^ n≤2400*(4761/4900:ℝ)^2400:=by
    have hg : ∀ d:ℕ,((2400+d:ℕ):ℝ)*(4761/4900:ℝ)^(2400+d) ≤
     2400*(4761/4900:ℝ)^2400:=fun d=>by
     induction d with
     | zero=>simp only[add_zero,cast_ofNat,le_rfl]
     | succ d ih =>
      refine le_trans ?_ ih
      rw[show 2400+(d+1)=(2400+d)+1 by omega,pow_succ,← mul_assoc,
        mul_right_comm ((2400+d+1:ℕ):ℝ)]
      exact d_
       (by push_cast;linarith [cast_nonneg (α:=ℝ) d]) (P_ (by norm_num) _)
    simpa only[Nat.add_sub_of_le hn] using hg (n-2400)
   have Gc : (4761/4900:ℝ)^25≤1/2:=by
    rw[show (25:ℕ)=5*5 by norm_num,pow_mul];exact (K_ (by norm_num)
     (show (4761/4900:ℝ)^5≤867/1000 by norm_num) 5).trans (by norm_num)
   have CG : (4761/4900:ℝ)^2400≤(1/2:ℝ)^35 :=
    (x_ (by norm_num) (by norm_num) (show 25*35≤2400 by omega)).trans
      (by rw[pow_mul];exact K_ (P_ (by norm_num) _) Gc 35)
   have m1:=a_ E5 (by norm_num : (0:ℝ)≤327)
   have m2 : (327:ℝ)*(2400*(4761/4900:ℝ)^2400)≤4/10000 :=
    (a_ (a_ CG (by norm_num))
      (by norm_num)).trans (by norm_num)
   rw[mul_assoc];exact m1.trans m2
  have JK : ∀ q ∈ yh,|qC Yp p q| ≤ 85*(49/25:ℝ)^2*(25/49:ℝ) ^ n :=
   fun q hq=>((kF Yp p q).1.trans (a_
    (x_ (by norm_num) (by norm_num) (XY q hq)) (by norm_num))).trans
    (H_ (by rw[show (25/49:ℝ) ^ n=(25/49)^(n-2)*(25/49)^2 by
      rw[← pow_add];congr 1;omega];ring))
  have Xv : ∀ f : Fin r → ℝ,(∀ q ∈ yh,f q≤327*(4761/4900:ℝ) ^ n) →
   ∑ q ∈ yh,f q≤4/10000:=fun f hf =>
   (L_ hf).trans (by
    simp only[xy];have Ax : (yh.card:ℝ)*327≤327*(n:ℝ):=by linarith
    rw[← mul_assoc];exact (d_ Ax (P_ (by norm_num) n)).trans QG)
  refine ⟨Xv _ fun q hq=>?_,Xv _ fun q hq=>(JK q hq).trans
   (mul_le_mul (by norm_num) (K_ (by norm_num) (by norm_num) n)
     (by positivity) (by norm_num))⟩
  have ha:=abs_le.mp (vI (⟨n-1,by dsimp[r];omega⟩ : Even r) p q)
  have hz : (69/50:ℝ)^(W1*jw r p q) ≤
   (69/50:ℝ)^(-3:ℤ)*((69/50:ℝ)^2) ^ n :=
   (zpow_le_zpow_right₀ (by norm_num) (show W1*jw r p q≤2*(n:ℤ)-3 by
     have GL : (r:ℤ)=2*(n:ℤ) - 2:=by dsimp only[r];omega
     rw[GL] at ha;rcases Yt with rfl|rfl<;>omega)).trans
   (H_ (by rw[sub_eq_neg_add,zpow_add₀ (by norm_num),← pow_mul,← qe, Nat.cast_mul,cast_ofNat]))
  refine (mul_le_mul (JK q hq) hz (Z_ (by norm_num) _) (by positivity)).trans ?_
  rw[show 85*(49/25:ℝ)^2*(25/49) ^ n*((69/50)^(-3:ℤ)*((69/50)^2) ^ n) =
   (85*(49/25)^2*(69/50)^(-3:ℤ))*((25/49)*(69/50)^2) ^ n by
    rw[mul_pow];ring]
  exact mul_le_mul (by norm_num) (H_ (by norm_num)) (by positivity) (by norm_num)
 have kP:=wc hn Yp;have jN : ∀ p : Fin r,
  let QB:=u_ fun q : Fin r=>qM q=(qO p+1) % 4∨qM q=(qO p+3) % 4
  (p ∈ G → (∀ W1:ℤ,(W1=1∨W1 = -1) →
   ∑ q ∈ QB,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤2/1000) ∧
   ∑ q ∈ QB,|qC Yp p q| ≤ 1/10000) ∧
  (∀ W1:ℤ,(W1=1∨W1 = -1) →
   ∑ q ∈ QB,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤14000):=by
  intro p QB;have QY : ∀ sh:ℕ,(sh=1∨sh=3) →
   let dp:=if sh=1 then n-2 - (2*p.1) % (n-1) else (2*p.1) % (n-1)
   let Wx:=u_ fun q : Fin r=>qM q=(qO p+sh) % 4
   (∀ W1:ℤ,(W1=1∨W1 = -1) → ∑ q ∈ Wx,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q) ≤
    6860*(69/70:ℝ) ^ dp) ∧
   ∑ q ∈ Wx,|qC Yp p q| ≤ 249*(69/70:ℝ) ^ dp:=by
   intro sh Au dp Wx;let fK : Fin r → ℕ:=fun q =>
    if sh=1 then (2*q.1+1) % (n-1) else n-2 - (2*q.1+1) % (n-1)
   have ZX : ∀ WM ∈ Wx,∀ WN ∈ Wx,fK WM=fK WN → WM=WN:=by
    intro WM Vw WN Vx he
    have:=k_ (2*WM.1+1) (z_ n (by omega))
    have:=k_ (2*WN.1+1) (z_ n (by omega))
    exact yK ((m_ Vw).2.trans (m_ Vx).2.symm)
     (by dsimp[fK] at he;split_ifs at he<;>omega)
   have QM : ∀ (ρ : ℝ),0 ≤ ρ → ρ < 1 → ∑ q ∈ Wx,ρ ^ (fK q)≤(1 - ρ)⁻¹:=fun ρ hρ0 hρ1=>by
    rw[← sum_image (f:=fun k => ρ ^ k) (g:=fK) ZX,← xf hρ0 hρ1]
    exact (xe hρ0 hρ1).sum_le_tsum _ fun _ _=>P_ hρ0 _
   have QN : ∀ q ∈ Wx, (((qJ Yp q).1.1.1.1.1:ℤ) - (qT Yp p).1.1.1.1).natAbs +
    (((qJ Yp q).1.1.1.2.1:ℤ) - (qT Yp p).1.1.1.2.1).natAbs =
    dp+fK q:=fun q hq=>by
    have hs:=(m_ hq).2;have UT : qM q≠(qO p+2) % 4:=by
     rw[hs];generalize qO p = sp;rcases Au with rfl | rfl <;> omega
    obtain ⟨_,e1,e3⟩:=kP p q UT;rcases Au with rfl|rfl
    · simpa [dp,fK] using e1 hs
    · simpa [dp,fK] using e3 hs
   refine ⟨fun W1 Yt=>?_,?_⟩
   · calc ∑ q ∈ Wx,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)
         ≤ ∑ q ∈ Wx,(71*(69/50:ℝ)*(69/70:ℝ) ^ dp)*(69/70:ℝ) ^ fK q :=
           L_ fun q hq=>by
             have hs:=(m_ hq).2;have UT : qM q≠(qO p+2) % 4:=by
               rw[hs];generalize qO p = sp;rcases Au with rfl | rfl <;> omega
             have ha:=(kP p q UT).1;have hd:=(kF Yp p q).2;rw[QN q hq] at ha hd
             have hz : (69/50:ℝ)^(W1*jw r p q) ≤
                 (69/50:ℝ)*(69/50:ℝ)^(dp+fK q):=by
               have U5 : W1*jw r p q≤((dp+fK q+1:ℕ):ℤ):=by
                 generalize jw r p q = z at ha ⊢;rcases Yt with rfl | rfl <;> omega
               refine (zpow_le_zpow_right₀ (by norm_num) U5).trans (H_ ?_)
               rw[qe,pow_succ,mul_comm]
             calc |qC Yp p q| * (69 / 50 : ℝ) ^ (W1 * jw r p q)
                 ≤ (71*(5/7:ℝ)^(dp+fK q)) *
                     ((69/50:ℝ)*(69/50:ℝ)^(dp+fK q)) :=
                   mul_le_mul hd hz (Z_ (by norm_num) _) (by positivity)
               _ = _:=by
                   have : (5/7:ℝ)^(dp+fK q)*(69/50:ℝ)^(dp+fK q) =
                       (69/70:ℝ) ^ dp*(69/70:ℝ) ^ fK q:=by
                     rw[← mul_pow,show (5/7:ℝ)*(69/50)=69/70 by norm_num,pow_add]
                   linarith
       _ ≤ (71 * (69 / 50 : ℝ) * (69 / 70 : ℝ) ^ dp) * (1 - 69 / 70 : ℝ)⁻¹ := by
           rw[← mul_sum];exact a_ (QM (69/70) (by norm_num) (by norm_num))
             (by positivity)
       _ ≤ 6860 * (69 / 70 : ℝ) ^ dp:=by
           rw[mul_right_comm];exact d_ (by norm_num)
             (P_ (by norm_num) dp)
   · calc ∑ q ∈ Wx,|qC Yp p q|
         ≤ ∑ q ∈ Wx,(71*(5/7:ℝ) ^ dp)*(5/7:ℝ) ^ fK q:=L_ fun q hq=>by
             have hd:=(kF Yp p q).2;rw[QN q hq,pow_add,← mul_assoc] at hd;exact hd
       _ ≤ (71 * (5 / 7 : ℝ) ^ dp) * (1 - 5 / 7 : ℝ)⁻¹ := by
           rw[← mul_sum];exact a_ (QM (5/7) (by norm_num) (by norm_num))
             (by positivity)
       _ ≤ 249 * (69 / 70 : ℝ) ^ dp:=by
           rw[mul_right_comm];exact mul_le_mul (by norm_num) (K_ (by norm_num) (by norm_num) dp)
             (P_ (by norm_num) dp) (by norm_num)
  have Q3 : (69/70:ℝ)^1150≤(1/2:ℝ)^23:=by
   have BD : (69/70:ℝ)^10≤867/1000:=by
    rw[show (10:ℕ)=5*2 by omega,pow_mul];exact (K_ (P_ (by norm_num) _)
      (by norm_num : (69/70:ℝ)^5≤931/1000) 2).trans (by norm_num)
   have GE : (69/70:ℝ)^50≤1/2:=by
    rw[show (50:ℕ)=10*5 by norm_num,pow_mul]
    exact (K_ (P_ (by norm_num) _) BD 5).trans (by norm_num)
   rw[show (1150:ℕ)=50*23 by norm_num,pow_mul];exact K_ (P_ (by norm_num) _) GE 23
  have yy : QB=(u_ fun q : Fin r=>qM q=(qO p+1) % 4) ∪
   (u_ fun q : Fin r=>qM q=(qO p+3) % 4):=by
   ext q;simp only[QB,mem_union,xx]
  obtain ⟨w1,u1⟩:=QY 1 (A_ rfl);obtain ⟨w3,u3⟩:=QY 3 (B_ rfl)
  simp only[↓reduceIte,show ¬(3=1) by omega] at w1 u1 w3 u3
  refine ⟨fun hp=>?_,fun W1 Yt=>?_⟩
  · obtain ⟨DI,FX⟩:=(jR p).mp hp
    have p1 : (69/70:ℝ)^(n-2 - (2*p.1) % (n-1))≤(1/2:ℝ)^23 :=
      (x_ (by norm_num) (by norm_num) (by omega)).trans Q3
    have p3 : (69/70:ℝ)^((2*p.1) % (n-1))≤(1/2:ℝ)^23 :=
      (x_ (by norm_num) (by norm_num) (by omega)).trans Q3
    refine ⟨fun W1 Yt=>?_,?_⟩
    · rw[yy]
      refine (wa _ _ fun _=>l_ (N_ _)
        (Z_ (by norm_num) _)).trans ?_
      have a:=w1 W1 Yt;have b:=w3 W1 Yt;norm_num at p1 p3;linarith
    · rw[yy]
      refine (wa _ _ fun _=>N_ _).trans ?_
      norm_num at p1 p3;linarith
  · rw[yy]
    refine (wa _ _ fun _=>l_ (N_ _)
      (Z_ (by norm_num) _)).trans ?_
    have p1 : (69/70:ℝ)^(n-2 - (2*p.1) % (n-1))≤1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have p3 : (69/70:ℝ)^((2*p.1) % (n-1))≤1:=pow_le_one₀ (by norm_num) (by norm_num)
    linarith [w1 W1 Yt,w3 W1 Yt]
 exact ⟨jK,fun p q h=>(kP p q h).1,jN⟩
private lemma wf {n : ℕ} (hn : 2400 ≤ n) :
 let Yp : 3 ≤ n := by omega
 let r:=2*(n-1);let G:=xW n
 (∀ p ∈ G,(25/96:ℝ) ≤ zQ p*qC Yp p p)∧(∀ p ∈ G,∀ UC : 0 < p.1,
  (25/96:ℝ) ≤ zQ p*qC Yp p ⟨p.1-1,by omega⟩) ∧
 (∀ p ∈ G,∀ W1:ℤ,(W1=1∨W1 = -1) →
  ∑ q : Fin r,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤7445/10000) ∧
 (∀ p ∈ G,∑ q ∈ G.filter (fun q=>q < p),|qC Yp p q| ≤ 317/1000) ∧
 (∀ p ∈ G,∑ q ∈ G.filter (fun q=>p < q),|qC Yp p q| ≤ 48/1000) ∧
 (∀ p ∈ G,∑ q ∈ G.filter (fun q=>p < q),
  |qC Yp p ⟨q.1-1,by have:=q.2;omega⟩| ≤
  317/1000) ∧
 (∀ p ∈ G,∑ q ∈ G.filter (fun q=>q < p),
  |qC Yp p ⟨q.1-1,by have:=q.2;omega⟩| ≤
  48/1000) ∧
 (∀ p : Fin r,∀ W1:ℤ,(W1=1∨W1 = -1) →
  ∑ q : Fin r,|qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤38000):=by
 intro Yp r G;let N:=4*(n-1);have HG : N=4*(n-1):=rfl
 have FB : r=2*(n-1):=rfl
 let qO : Fin r → ℕ:=fun p=>(2*p.1)/(n-1)
 let qM : Fin r → ℕ:=fun q=>(2*q.1+1)/(n-1)
 have Qv : ∀ p ∈ G,1152≤(2*p.1) % (n-1)∧(2*p.1) % (n-1)+1152 ≤ n-1 :=
  fun p=>(jR p).mp
 have yK : ∀ {WM WN : Fin r},qM WM=qM WN →
  (2*WM.1+1) % (n-1)=(2*WN.1+1) % (n-1) → WM=WN:=by
  intro WM WN hs hm;have d1:=h_ (2*WM.1+1) (n-1);have d2:=h_ (2*WN.1+1) (n-1)
  dsimp only[qM] at hs;rw[hs,hm] at d1;apply Fin.ext;omega
 have z7:=w8 hn Yp;have QO:=w9 Yp;obtain ⟨jK,AN,jN⟩:=we hn Yp;have yS : ∀ p : Fin r,qO p<4 :=
  fun p=>q_ (by have:=p.2;dsimp only[r] at this;linarith)
 have yT : ∀ q : Fin r,qM q<4 :=
  fun q=>q_ (by have:=q.2;dsimp only[r] at this;linarith)
 have jM : ∀ (p : Fin r) (f : Fin r → ℝ) (hf : ∀ q,0 ≤ f q) (Q : Fin r → Prop)
  [DecidablePred Q], ∑ q ∈ u_ Q,f q≤(∑ q ∈ (u_ fun q=>qM q=qO p).filter Q,f q) +
   (∑ q ∈ u_ fun q=>qM q=(qO p+1) % 4∨qM q=(qO p+3) % 4,f q) +
   (∑ q ∈ u_ fun q=>qM q=(qO p+2) % 4,f q):=by
  intro p f hf Q _;have UN : qO p<4:=yS p
  have VH : u_ Q ⊆ ((u_ fun q=>qM q=qO p).filter Q ∪
   u_ fun q=>qM q=(qO p+1) % 4∨qM q=(qO p+3) % 4) ∪
   u_ fun q=>qM q=(qO p+2) % 4:=by
   intro q hq;have U3 : qM q<4:=yT q
   have Ad : Q q:=(m_ hq).2
   by_cases h0 : qM q=qO p
   · exact Finset.mem_union_left _ (Finset.mem_union_left _
       (n_ ⟨xz h0,Ad⟩))
   · by_cases h2 : qM q=(qO p+2) % 4
     · exact Finset.mem_union_right _ ((xz h2))
     · exact Finset.mem_union_left _ (Finset.mem_union_right _
         ((xz (by omega))))
  exact (sum_le_sum_of_subset_of_nonneg VH fun q _ _=>hf q).trans
   ((wa _ _ hf).trans (add_le_add (wa _ _ hf) le_rfl))
 refine ⟨fun p hp=>(z7 p hp).1,fun p hp=>(z7 p hp).2.1,
  fun p hp W1 Yt=>?_,fun p hp=>?_,fun p hp=>?_,fun p hp=>?_,fun p hp=>?_,
  fun p W1 Yt=>?_⟩
 · have h:=jM p (fun q => |qC Yp p q| * (69/50:ℝ)^(W1*jw r p q))
     (fun _=>l_ (N_ _) (Z_ (by norm_num) _)) (fun _=>True)
   simp only[filter_true] at h;linarith [(z7 p hp).2.2.1 W1 Yt,((jN p).1 hp).1 W1 Yt,
     (jK p W1 Yt).1]
 · refine (sum_le_sum_of_subset_of_nonneg (t:=u_ (· < p))
     (fun q hq=>n_ ⟨w_ _,(m_ hq).2⟩)
     (fun _ _ _=>N_ _)).trans ?_
   linarith [jM p (fun q => |qC Yp p q|) (fun _=>N_ _) (· < p),
     (z7 p hp).2.2.2.1,((jN p).1 hp).2,(jK p 1 (A_ rfl)).2]
 · refine (sum_le_sum_of_subset_of_nonneg (t:=u_ (p < ·))
     (fun q hq=>n_ ⟨w_ _,(m_ hq).2⟩)
     (fun _ _ _=>N_ _)).trans ?_
   linarith [jM p (fun q => |qC Yp p q|) (fun _=>N_ _) (p < ·),
     (z7 p hp).2.2.2.2.1,((jN p).1 hp).2,(jK p 1 (A_ rfl)).2]
 · let sh : Fin r → Fin r:=fun q=>⟨q.1-1,by have:=q.2;omega⟩
   rw[← sum_image (f:=fun q' : Fin r => |qC Yp p q'|) (g:=sh) fun a ha b hb he=>f_ (by
     have:=((zT hn).2.2 a (m_ ha).1).1
     have:=((zT hn).2.2 b (m_ hb).1).1
     have:=xw he;dsimp[sh] at this;omega)]
   refine (sum_le_sum_of_subset_of_nonneg (t:=u_ (p ≤ ·))
     (fun q' Ad=>by
       rcases i_ Ad with ⟨q,hq,rfl⟩;have AJ : p.1 < q.1:=Fin.lt_def.mp (m_ hq).2
       exact (xz (Fin.le_def.mpr (by dsimp only[sh];omega))))
     (fun _ _ _=>N_ _)).trans ?_
   linarith [jM p (fun q => |qC Yp p q|) (fun _=>N_ _) (p ≤ ·),
     (z7 p hp).2.2.2.2.2.1,((jN p).1 hp).2,(jK p 1 (A_ rfl)).2]
 · let sh : Fin r → Fin r:=fun q=>⟨q.1-1,by have:=q.2;omega⟩
   rw[← sum_image (f:=fun q' : Fin r => |qC Yp p q'|) (g:=sh) fun a ha b hb he=>f_ (by
     have:=((zT hn).2.2 a (m_ ha).1).1
     have:=((zT hn).2.2 b (m_ hb).1).1
     have:=xw he;dsimp[sh] at this;omega)]
   refine (sum_le_sum_of_subset_of_nonneg
     (t:=u_ fun q' : Fin r=>q'.1+1 < p.1)
     (fun q' Ad=>by
       rcases i_ Ad with ⟨q,hq,rfl⟩;rcases m_ hq with ⟨hG,AJ⟩;have hq0:=((zT hn).2.2 q hG).1
       have DU : q.1 < p.1:=Fin.lt_def.mp AJ
       exact (xz (by dsimp only[sh];omega)))
     (fun _ _ _=>N_ _)).trans ?_
   linarith [jM p (fun q => |qC Yp p q|) (fun _=>N_ _)
       (fun q' => q'.1+1 < p.1),
     (z7 p hp).2.2.2.2.2.2,((jN p).1 hp).2,(jK p 1 (A_ rfl)).2]
 · have hsame_cor : ∑ q ∈ u_ (fun q : Fin r=>qM q=qO p),
       |qC Yp p q| * (69/50:ℝ)^(W1*jw r p q)≤14000:=by
     let sw:=u_ fun q : Fin r=>qM q=qO p;let fD : Fin r → ℕ × Bool:=fun q =>
       (((((2*q.1+1) % (n-1):ℕ):ℤ) - (((2*p.1) % (n-1):ℕ):ℤ)).natAbs,
        if (2*p.1) % (n-1)≤(2*q.1+1) % (n-1) then true else false)
     have Zi : ∀ WM ∈ sw,∀ WN ∈ sw,fD WM=fD WN → WM=WN:=by
       intro WM Vw WN Vx he;have e1:=c_ fst he;have e2:=c_ snd he;dsimp only[fD] at e1 e2
       refine yK ((m_ Vw).2.trans (m_ Vx).2.symm)
         ((show ∀ a b c:ℕ,((b:ℤ)-a).natAbs=((c:ℤ)-a).natAbs →
           (if a ≤ b then true else false)=(if a ≤ c then true else false) → b=c from
           fun a b c _ h2=>by
             by_cases g1 : a ≤ b<;>by_cases g2 : a ≤ c<;>simp only[g1,g2,↓reduceIte] at h2 <;>
               first | exact Bool.noConfusion h2 | omega) _ _ _ e1 e2)
     calc ∑ q ∈ sw,|qC Yp p q| * (69 / 50 : ℝ) ^ (W1 * jw r p q)
         ≤ ∑ q ∈ sw,(71*(69/50:ℝ))*(69/70:ℝ)^(fD q).1:=L_ fun q hq=>by
             have UG:=(m_ hq).2;have UT : qM q≠(qO p+2) % 4:=by
               rw[UG];have : qO p < 4:=yS p;generalize qO p = sp at this ⊢;omega
             have ha:=AN p q UT;have hd:=(kF Yp p q).2
             set d1:=(((qJ Yp q).1.1.1.1.1:ℤ) - (qT Yp p).1.1.1.1).natAbs +
               (((qJ Yp q).1.1.1.2.1:ℤ) - (qT Yp p).1.1.1.2.1).natAbs
             have QN : d1=(fD q).1:=by
               have : qO p<4:=yS p
               have:=k_ (2*p.1) (z_ n (by omega))
               have:=k_ (2*q.1+1) (z_ n (by omega))
               obtain ⟨pu,pv⟩:=QO ⟨2*p.1,by omega⟩;obtain ⟨qu,qv⟩:=QO ⟨2*q.1+1,by omega⟩
               dsimp only at pu pv qu qv;dsimp only[d1,fD];rw[show (qT Yp p).1.1.1.1.1=_ from pu,
                 show (qT Yp p).1.1.1.2.1.1=_ from pv, show (qJ Yp q).1.1.1.1.1=_ from qu,
                 show (qJ Yp q).1.1.1.2.1.1=_ from qv]
               have VU : 2*p.1/(n-1)<4:=yS p
               have Kz:=k_ (2*p.1) (z_ n (by omega));have VB:=k_ (2*q.1+1) (z_ n (by omega))
               dsimp only[qO,qM] at UG
               generalize 2 * p.1 / (n - 1) = sp at VU UG ⊢
               generalize (2 * p.1) % (n - 1) = ap at Kz ⊢
               generalize (2 * q.1 + 1) % (n - 1) = aq at VB ⊢
               rcases (zb sp (by omega)) with rfl|rfl|rfl|rfl <;>
                 (rw[UG];simp only[Nat.reduceEqDiff,↓reduceIte];omega)
             have hz : (69/50:ℝ)^(W1*jw r p q)≤(69/50:ℝ)*(69/50:ℝ) ^ d1:=by
               have U5 : W1*jw r p q≤((d1+1:ℕ):ℤ):=by
                 generalize jw r p q = z at ha ⊢;rcases Yt with rfl | rfl <;> omega
               exact (zpow_le_zpow_right₀ (by norm_num) U5).trans
                 (H_ (by rw[qe,pow_succ,mul_comm]))
             refine (mul_le_mul hd hz (Z_ (by norm_num) _) (by positivity)).trans
               (H_ ?_)
             rw[QN]
             have : (5/7:ℝ)^(fD q).1*(69/50:ℝ)^(fD q).1=(69/70:ℝ)^(fD q).1 :=
               by
               rw[← mul_pow];norm_num
             linarith
       _ ≤ (71 * (69 / 50 : ℝ)) * (2 * (1 - 69 / 70 : ℝ)⁻¹):=by
           rw[← mul_sum];refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
           rw[← sum_image (f:=fun kb:ℕ × Bool=>(69/70:ℝ) ^ kb.1) (g:=fD) Zi]
           have wr : sw.image fD ⊆ range n ×ˢ (univ : Finset Bool):=by
             intro kb Do;rcases i_ Do with ⟨q,_,rfl⟩;refine mem_product.mpr ⟨mem_range.mpr ?_,w_ _⟩
             exact (show ∀ a b:ℕ,a < n-1 → b < n-1 → ((b:ℤ)-a).natAbs < n from
               fun _ _ _ _=>by omega) _ _
               (k_ _ (by omega)) (k_ _ (by omega))
           refine (sum_le_sum_of_subset_of_nonneg wr fun _ _ _=>by positivity).trans ?_
           rw[sum_product];simp only[sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,
             cast_ofNat,← mul_sum]
           refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
           rw[← xf (by norm_num : (0:ℝ)≤69/70) (by norm_num)]
           exact (xe (by norm_num) (by norm_num)).sum_le_tsum _
             fun _ _=>by positivity
       _ ≤ 14000:=by norm_num
   have h:=jM p (fun q => |qC Yp p q| * (69/50:ℝ)^(W1*jw r p q))
     (fun _=>l_ (N_ _) (Z_ (by norm_num) _)) (fun _=>True)
   simp only[filter_true] at h;linarith [hsame_cor,(jN p).2 W1 Yt,(jK p W1 Yt).1]
private lemma wg (n : ℕ) (T : Finset (D_ n)) : gridSetConductance n T =
 (∑ M ∈ T, ∑ M' : D_ n, if M' ∈ T then 0 else S_ n M M') / (T.card : ℝ) := by
 have Kl : ∀ M' : D_ n,M'.1 ∈ T.image qy ↔ M' ∈ T :=
  fun M' => ⟨fun h=>by rcases i_ h with ⟨K,hK,e⟩;exact s_ e▸hK, fun h=>X_ _ h⟩
 unfold gridSetConductance;refine c_ (· / (T.card:ℝ)) (C_ fun M _=>C_ fun M' _=>?_)
 by_cases h : M' ∈ T
 · rw[if_pos ((Kl M').mpr h),if_pos h]
 · rw[if_neg (mt (Kl M').mp h),if_neg h]
private lemma wh {n : ℕ} (Ux : 2400 ≤ n) (Yq : 1 ≤ n) (Yp : 3 ≤ n) (hA : IsUnit (qS n).det) (z8 : ℝ)
 (UM : z8 = 4 * (100 / 89 : ℝ) * (69 / 50 : ℝ) ^ (6 : ℤ) * ((100 / 89 : ℝ) * 38001) ^ 4616)
 (d : ℕ) (UE : 2 * n - 2 ≤ d) (UR : d ≤ 2 * n + 1) :
 ((u_ fun M : D_ n => q6 Yq M.1 = d).card : ℝ) ≤
  |(qS n).det| * (z8 / 2) * ((1705 / 1000 : ℝ) / (69 / 50)) ^ (2 * n) := by
 set r:=2*(n-1);set G:=xW n;have QF : 0 < |(qS n).det|:=abs_pos.mpr hA.ne_zero
 obtain ⟨Al,UQ,UP⟩:=zT Ux;obtain ⟨Ef,EH,F6,_,_,_,_,B6⟩:=wf Ux
 let Md:=u_ fun M : D_ n=>q6 Yq M.1=d;let Qy : Finset (Finset (Fin r) × Finset (Fin r)) :=
  Md.image fun M=>(q5 Yp M,xB Yp M)
 have Zh : (Md.card:ℝ) ≤
  |(qS n).det| * ∑ IJ ∈ Qy,
   (if h : IJ.1.card=IJ.2.card then
    let Vr : ↥IJ.1 ≃ ↥IJ.2:=(xv h)
    |((qC Yp).submatrix (fun i : ↥IJ.1=>i.1)
     (fun j : ↥IJ.1=>(Vr j).1)).det|
    else 0):=by
  have h1 : Md.card ≤ ∑ IJ ∈ Qy, (u_ fun M : D_ n=>q5 Yp M=IJ.1∧xB Yp M=IJ.2).card:=by
   have wr : Md ⊆ Qy.biUnion (fun IJ=>u_ fun M : D_ n =>
    q5 Yp M=IJ.1∧xB Yp M=IJ.2):=fun M hM =>
    mem_biUnion.mpr ⟨(q5 Yp M,xB Yp M), X_ _ hM,n_ ⟨w_ _,rfl,rfl⟩⟩
   exact (card_le_card wr).trans card_biUnion_le
  refine (Nat.cast_le.mpr h1).trans ?_
  rw[Nat.cast_sum,mul_sum];refine L_ fun IJ Ce=>?_
  rcases i_ Ce with ⟨M,hM,Cq⟩;have GX : q6 Yq M.1=d:=(m_ hM).2
  obtain ⟨BE,_,_,_,_,D6,_⟩:=jQ Yp M;have y6 : IJ.1.card=IJ.2.card:=by rw[← Cq];exact BE
  have Ys : IJ.1.Nonempty:=nonempty_iff_ne_empty.mpr fun he=>by
   have GV : q5 Yp M = ∅:=(c_ fst Cq).trans he
   rcases D6 GV with g|g<;>omega
  rw[dif_pos y6];exact vU Yp hA IJ.1 IJ.2 Ys y6
   ((xv y6))
 have Zp:=jz (r:=r) (by dsimp[r];omega) (qC Yp) G
   (K:=38000) (by norm_num) (2*n-6) (by dsimp[r];omega)
   (fun p hp=>by simpa only[one_mul] using F6 p hp 1 (A_ rfl))
   (fun p hp=>by simpa only[neg_one_mul] using F6 p hp (-1) (B_ rfl))
   (fun p hp=>(Ef p hp).trans ((le_abs_self _).trans_eq
     (by rw[abs_mul];dsimp only[zQ];split_ifs<;>norm_num)))
   (fun p hp=>⟨(UP p hp).1,(EH p hp (UP p hp).1).trans ((le_abs_self _).trans_eq
     (by rw[abs_mul];dsimp only[zQ];split_ifs<;>norm_num))⟩)
   (fun p hp=>(UP p hp).2)
   (fun p _=>by simpa only[one_mul] using B6 p 1 (A_ rfl))
   (fun p _=>by simpa only[neg_one_mul] using B6 p (-1) (B_ rfl))
   Qy (fun IJ Ce=>by
     rcases i_ Ce with ⟨M,hM,rfl⟩;have GX : q6 Yq M.1=d:=(m_ hM).2
     obtain ⟨BE,Gg,G6,ES,A1,_,_⟩:=jQ Yp M;exact ⟨BE,_,by omega,by dsimp[r];omega,ES,A1⟩)
 refine Zh.trans ((a_ Zp QF.le).trans ?_)
 rw[mul_assoc |(qS n).det| (z8/2)];refine mul_le_mul_of_nonneg_left ?_ QF.le
 have h1 : ((100/89:ℝ)*(1+38000))^(r - G.card)≤((100/89:ℝ)*38001)^4616:=by
  rw[show (1+38000:ℝ)=38001 by norm_num];exact pow_le_pow_right₀ (by norm_num) UQ
 have h2 : (1705/1000:ℝ) ^ G.card≤(1705/1000:ℝ)^(2*n) :=
  pow_le_pow_right₀ (by norm_num) (Al.trans (by omega))
 have h3 : (69/50:ℝ)^(-((2*n - 6:ℕ):ℤ)) =
  (69/50:ℝ)^(6:ℤ)*((69/50:ℝ)⁻¹)^(2*n):=by
  have : -((2*n - 6:ℕ):ℤ)=(6:ℤ) + -((2*n:ℕ):ℤ):=by omega
  rw[this,zpow_add₀ (by norm_num),zpow_neg,qe,inv_pow]
 have AR : (2*(100/89:ℝ)*(69/50:ℝ)^(6:ℤ)) *
  (((100/89:ℝ)*(1+38000))^(r - G.card)*(1705/1000:ℝ) ^ G.card) ≤
  (z8/2)*(1705/1000:ℝ)^(2*n):=by
  refine (a_
   (mul_le_mul h1 h2 (P_ (by norm_num) _) (P_ (by norm_num) _))
   (by positivity)).trans (H_ ?_)
  rw[UM];generalize ((100 / 89 : ℝ) * 38001) ^ 4616 = P;ring
 have Df:=d_ AR
  (P_ (by norm_num : (0:ℝ)≤(69/50)⁻¹) (2*n))
 rw[h3,show (1705/1000/(69/50):ℝ)=(1705/1000)*(69/50)⁻¹ from
  div_eq_mul_inv _ _]
 refine le_trans (H_ ?_)
  (Df.trans (H_ ((mul_assoc (z8/2) _ _).trans (by rw[← mul_pow]))))
 generalize (69 / 50 : ℝ) ^ (6 : ℤ) = Q;generalize (69 / 50 : ℝ)⁻¹ ^ (2 * n) = R;ring
private lemma wj : ∃ V6 : ℝ, 0 < V6 ∧ ∀ n : ℕ, 2 ≤ n →
 ∃ S : Finset (D_ n), S.Nonempty ∧ 2 * S.card ≤ Fintype.card (D_ n) ∧
  gridSetConductance n S ≤ V6 * (99 / 100 : ℝ) ^ n := by
 have kS : 0 < xR:=by dsimp only[xR];norm_num
 have hdG : 1 ≤ xR:=by dsimp only[xR];norm_num
 obtain ⟨z8,UM⟩ : ∃ x:ℝ,x=4*(100/89:ℝ)*(69/50:ℝ)^(6:ℤ) *
  ((100/89:ℝ)*38001)^4616:=⟨_,rfl⟩
 obtain ⟨z3,Uy⟩ : ∃ x:ℝ,x=xR^(-(4618:ℤ)):=⟨_,rfl⟩;have hcdP : 0 < z3:=Uy▸zpow_pos kS _
 have hcnP : 0 < z8:=UM ▸
  mul_pos (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
 obtain ⟨V6,hC₁_pos,hC₁_l,hC₁_r⟩ : ∃ x:ℝ,0 < x∧z8/z3 ≤ x∧(100/99:ℝ)^2400 ≤ x :=
  ⟨max (z8/z3) ((100/99:ℝ)^2400), lt_of_lt_of_le (div_pos hcnP hcdP) (le_max_left _ _),
   le_max_left _ _,le_max_right _ _⟩
 refine ⟨V6,hC₁_pos,fun n hn=>?_⟩
 have Yq : 1 ≤ n:=by omega
 let x0 : Finset (D_ n):=u_ fun M=>q6 Yq M.1<2*n
 let x4 : Finset (D_ n):=u_ fun M=>2*n ≤ q6 Yq M.1
 have Je : x0.Nonempty:=⟨x6 Yq true, (xz (by rw[kq];omega))⟩
 have Jm : x4.Nonempty:=⟨x6 Yq false, (xz (by rw[kr];omega))⟩
 let S : Finset (D_ n) :=
  if 2*x0.card ≤ Fintype.card (D_ n) then x0 else x4
 have JD : S.Nonempty:=by dsimp[S];split_ifs;exacts [Je,Jm]
 have Zm : 2*S.card ≤ Fintype.card (D_ n):=by
  dsimp[S];split_ifs with h
  · exact h
  · have DC : x4=u_ (fun M : D_ n => ¬q6 Yq M.1<2*n):=filter_congr fun _ _=>not_lt.symm
    have Qq : x0.card+x4.card=Fintype.card (D_ n):=by
      rw[DC];exact xl _
    omega
 have hCe:=wg n;refine ⟨S,JD,Zm,?_⟩
 by_cases Ux : 2400 ≤ n
 · have Yp : 3 ≤ n:=by omega
   set r:=2*(n-1);have FB : r=2*(n-1):=rfl
   set G:=xW n;obtain ⟨hA,_⟩:=kB n;have QF : 0 < |(qS n).det|:=abs_pos.mpr hA.ne_zero
   obtain ⟨Al,UQ,UP⟩:=zT Ux;obtain ⟨Ef,EH,_,Dc,EO,Eg,Dj,_⟩:=wf Ux;have hsl:=wh Ux Yq Yp hA z8 UM
   have V3 : ∀ i : ↥G,|zQ i.1| = 1:=fun i=>by
     dsimp[zQ];split_ifs<;>norm_num
   obtain ⟨Bw,Bs⟩:=v8 Ux hA;let oG : Fin G.card ≃o ↥G:=G.orderIsoOfFin rfl
   have ZH : z3*xR^(2*n) ≤ xR ^ G.card:=by
     rw[Uy];rw[← qe xR (2*n),← zpow_add₀ kS.ne', ← qe xR G.card];exact zpow_le_zpow_right₀ hdG
       (by have : r - G.card≤4616:=UQ;have : G.card≤2*n - 8:=Al
           rw[FB] at *;omega)
   have KU : ∀ (k : Fin G.card) (f : Fin r → Fin r) (Wu:Bool),
       ∑ t ∈ u_ (fun t : Fin G.card=>if Wu then t < k else k < t),
         |(1+of fun i j : ↥G=>zQ i.1*qC Yp i.1 (f j.1))
           (oG k) (oG t)| =
       ∑ q ∈ G.filter (fun q=>if Wu then q<(oG k).1 else (oG k).1 < q),
         |qC Yp (oG k).1 (f q)|:=fun k f b =>
     sum_bij (fun t _=>(oG t).1)
       (fun t ht=>n_ ⟨(oG t).2,by
         have h:=(m_ ht).2;cases b<;>simpa using oG.lt_iff_lt.mpr
           (by simpa using h)⟩)
       (fun _ _ _ _ h=>oG.injective (s_ h))
       (fun q hq=>by
         rcases m_ hq with ⟨GN,Ej⟩;refine ⟨oG.symm ⟨q,GN⟩,(xz (?_)), c_ qy (oG.apply_symm_apply _)⟩
         cases b<;>simp only[qa,↓reduceIte] at Ej ⊢ <;>
           exact oG.lt_iff_lt.mp (by rw[oG.apply_symm_apply];exact Ej))
       (fun t ht=>by
         have Ys : oG k≠oG t:=by
           have h:=(m_ ht).2;cases b<;>[exact ne_of_lt (oG.lt_iff_lt.mpr (by simpa using h));
             exact ne_of_gt (oG.lt_iff_lt.mpr (by simpa using h))]
         change |(if oG k=oG t then (1:ℝ) else 0)+_| = _
         rw[if_neg Ys,zero_add,of_apply,abs_mul,V3,one_mul])
   clear UM Uy;have Q9 : ∀ (f : Fin r → Fin r) (Vg : Finset (D_ n)),
       |(qS n).det| *
         |(1+of fun i j : ↥G=>zQ i.1*qC Yp i.1 (f j.1)).det| ≤
         (Vg.card:ℝ) →
       xR ^ G.card≤(reindex oG.toEquiv.symm oG.toEquiv.symm
           (1+of fun i j : ↥G=>zQ i.1*qC Yp i.1 (f j.1))).det →
       |(qS n).det| * z3*xR^(2*n)≤(Vg.card:ℝ) :=
     fun f Vg hlb FP=>le_trans (by
       rw[mul_assoc];rw[det_reindex_self] at FP;exact a_
         (ZH.trans (FP.trans (le_abs_self _))) QF.le) hlb
   have XG : ∀ (k : Fin G.card) (f : Fin r → Fin r),
       (25/96:ℝ) ≤ zQ (oG k).1*qC Yp (oG k).1 (f (oG k).1) →
       (121/96:ℝ)≤(reindex oG.toEquiv.symm oG.toEquiv.symm
         (1+of fun i j : ↥G=>zQ i.1*qC Yp i.1 (f j.1))) k k :=
     fun k f h=>by
       change (121/96:ℝ)≤(if oG k=oG k then (1:ℝ) else 0) +
         zQ (oG k).1*qC Yp (oG k).1 (f (oG k).1)
       rw[if_pos rfl];linarith
   have QR : ∀ (k : Fin G.card) (f : Fin r → Fin r) (b:Bool),
       ∑ t ∈ u_ (fun t : Fin G.card=>if b then t < k else k < t),
         |(reindex oG.toEquiv.symm oG.toEquiv.symm
           (1+of fun i j : ↥G=>zQ i.1*qC Yp i.1 (f j.1))) k t| =
       ∑ q ∈ G.filter (fun q=>if b then q<(oG k).1 else (oG k).1 < q),
         |qC Yp (oG k).1 (f q)|:=KU
   have hSpG:=Q9 id x0 Bw (ju _
     (fun k=>XG k id (Ef (oG k).1 (oG k).2))
     (fun k=>(QR k id true).trans_le (Dc (oG k).1 (oG k).2))
     (fun k=>(QR k id false).trans_le (EO (oG k).1 (oG k).2)))
   let ZR : Fin r → Fin r:=fun q=>⟨q.1-1,by have:=q.2;omega⟩
   have hScG:=Q9 ZR x4 Bs (jv _
     (fun k=>XG k ZR (EH (oG k).1 (oG k).2 (UP (oG k).1 (oG k).2).1))
     (fun k=>(QR k ZR false).trans_le (Eg (oG k).1 (oG k).2))
     (fun k=>(QR k ZR true).trans_le (Dj (oG k).1 (oG k).2)))
   have hLp : ∀ M M' : D_ n,S_ n M M' ≠ 0 → ((q6 Yq M'.1:ℤ) - (q6 Yq M.1:ℤ)).natAbs≤2:=by
     intro M M' Ys;dsimp only[S_,faceFlipStep] at Ys
     have hc : (u_ fun f : F_ n=>R_ n f M.1=M'.1).Nonempty :=
       card_pos.mp (Nat.pos_of_ne_zero fun h0=>Ys (by rw[h0,cast_zero,zero_div]))
     rcases hc with ⟨f,hf⟩;rw[← (m_ hf).2];exact kj hn f M.1
   have hcB : ∀ (T : Finset (D_ n)) (Vp Vq:ℕ),
       (2*n-2 ≤ Vp∧Vp≤2*n+1) → (2*n-2 ≤ Vq∧Vq≤2*n+1) →
       (∀ M ∈ T,∀ M' : D_ n,M' ∉ T → S_ n M M' ≠ 0 → q6 Yq M.1=Vp∨q6 Yq M.1=Vq) →
       |(qS n).det| * z3*xR^(2*n)≤(T.card:ℝ) →
       gridSetConductance n T ≤ V6*(99/100:ℝ) ^ n:=by
     intro T Vp Vq hd₁ hd₂ Cu D2
     rw[hCe T];let V4:=u_ fun M : D_ n=>q6 Yq M.1=Vp;let V5:=u_ fun M : D_ n=>q6 Yq M.1=Vq
     have J6 : ∀ {α : Type} [Fintype α] [DecidableEq α] (P : α → α → ℝ)
         (U B C : Finset α),(∀ x y,0 ≤ P x y) → (∀ x,∑ y,P x y=1) →
         (∀ x ∈ U,∀ y,y ∉ U → P x y≠0 → x ∈ B∨x ∈ C) →
         (∑ x ∈ U,∑ y,if y ∈ U then 0 else P x y)≤(B.card:ℝ)+(C.card:ℝ) :=
       fun P U B C h0 h1 hb=>by
         rw[← sum_subset (filter_subset (· ∈ B ∪ C) U) fun x hx h=>qh fun y _=>by
             split_ifs with g;· rfl
             · exact O_.mp fun p=>h (n_ ⟨hx,mem_union.mpr (hb x hx y g p)⟩)]
         refine ((L_ fun x _=>(L_ fun y _=>by
           split_ifs;exacts [h0 x y,le_rfl]).trans (h1 x).le).trans
           (sum_le_sum_of_subset_of_nonneg (fun _ h=>(m_ h).2)
             fun _ _ _=>zero_le_one)).trans ?_
         rw[xy,mul_one];exact_mod_cast card_union_le B C
     have VS:=J6 (S_ n) T V4 V5 (jF n) (k1 Yq)
       fun M hM M' BP Ys=>(Cu M hM M' BP Ys).imp
         (fun h=>(xz h))
         (fun h=>(xz h))
     have Kt : (∑ M ∈ T,∑ M' : D_ n,if M' ∈ T then 0 else S_ n M M') ≤
         |(qS n).det| * z8*((1705/1000:ℝ)/(69/50))^(2*n):=by
       linarith [VS,hsl Vp hd₁.1 hd₁.2,hsl Vq hd₂.1 hd₂.2]
     have QV : 0 < |(qS n).det| * z3*xR^(2*n):=mul_pos (mul_pos QF hcdP) (pow_pos kS _)
     have Z4 : (((1705/1000:ℝ)/(69/50))/xR)^2≤99/100:=by
       dsimp only[xR];norm_num
     calc (∑ M ∈ T,∑ M' : D_ n,if M' ∈ T then 0 else S_ n M M') /
           (T.card:ℝ)
         ≤ (|(qS n).det| * z8*((1705/1000:ℝ)/(69/50))^(2*n)) /
             (|(qS n).det| * z3*xR^(2*n)) :=
           div_le_div₀ (l_ (l_ (N_ _) hcnP.le)
             (P_ (by norm_num) _)) Kt QV D2
       _ = (z8 / z3) * ((((1705 / 1000 : ℝ) / (69 / 50)) / xR) ^ 2) ^ n:=by
           rw[mul_assoc |(qS n).det|,mul_assoc |(qS n).det|,
               mul_div_mul_left _ _ QF.ne',← div_mul_div_comm,← div_pow,pow_mul]
       _ ≤ V6 * (99 / 100 : ℝ) ^ n := mul_le_mul hC₁_l (K_ (sq_nonneg _) Z4 n)
             (P_ (sq_nonneg _) _) hC₁_pos.le
   dsimp only[S];split_ifs with FE
   · refine hcB x0 (2*n-2) (2*n-1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
       (fun M hM M' BP Ys=>?_) hSpG
     have a:=(m_ hM).2;have b : 2*n ≤ q6 Yq M'.1:=not_lt.mp fun g=>BP ((xz g))
     have c:=hLp M M' Ys;omega
   · refine hcB x4 (2*n) (2*n+1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
       (fun M hM M' BP Ys=>?_) hScG
     have a : 2*n ≤ q6 Yq M.1:=(m_ hM).2
     have b : q6 Yq M'.1<2*n:=not_le.mp fun g=>BP ((xz g))
     have c:=hLp M M' Ys;omega
 · rw[hCe S]
   have QJ : (0:ℝ)<(S.card:ℝ):=cast_pos.mpr JD.card_pos
   have GQ : ∀ {α : Type} [Fintype α] [DecidableEq α] (P : α → α → ℝ) (U : Finset α),
       (∀ x y,0 ≤ P x y) → (∀ x,∑ y,P x y=1) →
       (∑ x ∈ U,∑ y,if y ∈ U then 0 else P x y)≤(U.card:ℝ):=fun P U h0 h1 =>
     (L_ fun x _=>(L_ fun y _=>by
       split_ifs;exacts [h0 x y,le_rfl]).trans (h1 x).le).trans
       (by rw[xy,mul_one])
   have Zb:=(div_le_one QJ).mpr (GQ _ S (jF n) (k1 Yq));refine Zb.trans ?_
   have h1 : (1:ℝ)≤(100/99:ℝ)^2400*(99/100:ℝ) ^ n:=by
     have : (100/99:ℝ) ^ n*(99/100:ℝ) ^ n=1:=by rw[← mul_pow];norm_num
     rw[← this];exact d_
       (pow_le_pow_right₀ (by norm_num) (by omega)) (P_ (by norm_num) _)
   exact h1.trans (d_ hC₁_r (P_ (by norm_num) _))
private lemma wk {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
 C * (100 / 99 : ℝ) ^ n ≤ (dimerMixingTime n ε : ℝ) := by
 obtain ⟨V6,hC₁,yv⟩:=wj;refine ⟨(1/2 - ε)/V6,div_pos (by linarith) hC₁,fun n hn=>?_⟩
 obtain ⟨S,Jq,Ap,hSφ⟩:=yv n hn;have : Nonempty (D_ n):=k3 n
 have hcP : (0:ℝ)<(Fintype.card (D_ n):ℝ):=cast_pos.mpr Fintype.card_pos
 have QJ : (0:ℝ)<(S.card:ℝ):=cast_pos.mpr Jq.card_pos
 have hπS : ∑ _ ∈ S,Y_ n=(S.card:ℝ)/(Fintype.card (D_ n):ℝ):=by
  simp only[xy,Y_,uniformDimer,div_eq_mul_inv]
 set φ : ℝ:=V6*(99/100:ℝ) ^ n
 have hφ : 0 < φ:=mul_pos hC₁ (pow_pos (by norm_num) n)
 have JX : ∑ M ∈ S,∑ M' : D_ n, (if M' ∈ S then 0 else Y_ n*S_ n M M') ≤ φ * ∑ _ ∈ S,Y_ n:=by
  rw[wg n S,div_le_iff₀ QJ] at hSφ
  have Kw : ∀ {α : Type} [Fintype α] [DecidableEq α] (c:ℝ) (P : α → α → ℝ) (U : Finset α),
   (∑ x ∈ U,∑ y,if y ∈ U then 0 else c*P x y) =
    c * ∑ x ∈ U,∑ y,if y ∈ U then 0 else P x y:=fun c P U=>by
   simp_rw [mul_sum,mul_ite,mul_zero]
  rw[Kw,hπS];dsimp only[Y_,uniformDimer]
  have:=a_ hSφ (inv_nonneg.mpr hcP.le)
  linarith [show (Fintype.card (D_ n):ℝ)⁻¹ * (φ * (S.card:ℝ)) =
   φ * ((S.card:ℝ)/(Fintype.card (D_ n):ℝ)) by ring]
 have hlb:=zl (k2 (by omega))
   (fun M=>by
     have h:=jk hn M;simpa only[xA,dimerTVDist,jG] using h)
   S (by rw[hπS];exact div_pos QJ hcP)
   (by rw[hπS,div_le_iff₀ hcP]
       have : (2:ℝ)*(S.card:ℝ)≤(Fintype.card (D_ n):ℝ):=by
         exact_mod_cast Ap
       linarith)
   hφ hε0 hεhalf JX
 have Jt : (sInf {t:ℕ | ∀ M : D_ n, xA (qG (S_ n) t M) (fun _=>Y_ n) ≤ ε}) =
  dimerMixingTime n ε:=by
  dsimp only[dimerMixingTime,dimerTVDist,xA];simp_rw [jG]
 rw[Jt] at hlb;refine (H_ ?_).trans hlb
 dsimp only[φ];rw[show (100/99:ℝ) ^ n=((99/100:ℝ) ^ n)⁻¹ by rw[← inv_pow];norm_num]
 simp only[div_eq_mul_inv,mul_inv_rev];ring
end

/-! ## Exported theorems -/

/-- Exact vertex count `4n(n + 1)` of `sqOctGrid n`. -/
theorem sqOctGrid_card_vertices (n : ℕ) :
    Fintype.card (GridVertex n) = 4 * n * (n + 1) :=
  zm n

/-- Exact bounded-face count `n^2 + (n - 1)^2` of `sqOctGrid n`. -/
theorem sqOctGrid_card_faces (n : ℕ) :
    Fintype.card (GridFace n) = n ^ 2 + (n - 1) ^ 2 :=
  k4 n

/-- Every `sqOctGrid n` admits a dimer cover. -/
theorem sqOctGrid_dimerCover_nonempty (n : ℕ) : Nonempty (DimerCover n) :=
  k3 n

/-- Stochasticity of `faceFlipStep n` for every `n ≥ 1`. -/
theorem sqOctGrid_faceFlip_stochastic {n : ℕ} (hn : 1 ≤ n) (M : DimerCover n) :
    ∑ M' : DimerCover n, faceFlipStep n M M' = 1 :=
  k1 hn M

/-- Reversibility of `faceFlipStep n` with respect to `uniformDimer n` for every `n ≥ 1`. -/
theorem sqOctGrid_faceFlip_reversible {n : ℕ} (hn : 1 ≤ n) (M M' : DimerCover n) :
    uniformDimer n * faceFlipStep n M M' = uniformDimer n * faceFlipStep n M' M :=
  zt hn M M'

/-- Ergodicity of the uniform face-rotation chain on `DimerCover n` for every `n ≥ 2`. -/
theorem sqOctGrid_faceFlip_ergodic {n : ℕ} (hn : 2 ≤ n) (M : DimerCover n) :
    Filter.Tendsto
      (fun t : ℕ => dimerTVDist n (faceFlipPow n t M) (fun _ => uniformDimer n))
      Filter.atTop (nhds 0) :=
  jk hn M

/-- Exponential `O((99 / 100)^n)` bottleneck conductance of `faceFlipStep n` for all `n ≥ 2`. -/
theorem sqOctGrid_conductance_exponential_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ S : Finset (DimerCover n), S.Nonempty ∧ 2 * S.card ≤ Fintype.card (DimerCover n) ∧
        gridSetConductance n S ≤ C * (99 / 100 : ℝ) ^ n :=
  wj

/-- Exponential `Ω((100 / 99)^n)` mixing-time lower bound on `sqOctGrid n` for `ε ∈ (0, 1 / 2)`. -/
theorem sqOctGrid_mixingTime_exponential_lower {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C * (100 / 99 : ℝ) ^ n ≤ (dimerMixingTime n ε : ℝ) :=
  wk hε0 hεhalf

/-- Main theorem (MathOverflow 168637): exponential `1 / 4`-mixing time on `sqOctGrid n`. -/
theorem mathoverflow_168637 :
    ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 1 < α ∧
      ∀ n : ℕ, 2 ≤ n → C * α ^ n ≤ (dimerMixingTime n (1 / 4) : ℝ) := by
  obtain ⟨C, hC, hlb⟩ :=
    sqOctGrid_mixingTime_exponential_lower (ε := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨C, hC, 100 / 99, by norm_num, hlb⟩

end Mathoverflow168637

end
