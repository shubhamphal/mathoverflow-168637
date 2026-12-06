module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow168637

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

theorem sqOctGrid_card_vertices (n : ℕ) :
    Fintype.card (GridVertex n) = 4 * n * (n + 1) := by sorry

theorem sqOctGrid_card_faces (n : ℕ) :
    Fintype.card (GridFace n) = n ^ 2 + (n - 1) ^ 2 := by sorry

theorem sqOctGrid_dimerCover_nonempty (n : ℕ) : Nonempty (DimerCover n) := by sorry

theorem sqOctGrid_faceFlip_stochastic {n : ℕ} (hn : 1 ≤ n) (M : DimerCover n) :
    ∑ M' : DimerCover n, faceFlipStep n M M' = 1 := by sorry

theorem sqOctGrid_faceFlip_reversible {n : ℕ} (hn : 1 ≤ n) (M M' : DimerCover n) :
    uniformDimer n * faceFlipStep n M M' = uniformDimer n * faceFlipStep n M' M := by sorry

theorem sqOctGrid_faceFlip_ergodic {n : ℕ} (hn : 2 ≤ n) (M : DimerCover n) :
    Filter.Tendsto
      (fun t : ℕ => dimerTVDist n (faceFlipPow n t M) (fun _ => uniformDimer n))
      Filter.atTop (nhds 0) := by sorry

theorem sqOctGrid_conductance_exponential_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ S : Finset (DimerCover n), S.Nonempty ∧ 2 * S.card ≤ Fintype.card (DimerCover n) ∧
        gridSetConductance n S ≤ C * (99 / 100 : ℝ) ^ n := by sorry

theorem sqOctGrid_mixingTime_exponential_lower {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C * (100 / 99 : ℝ) ^ n ≤ (dimerMixingTime n ε : ℝ) := by sorry

theorem mathoverflow_168637 :
    ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 1 < α ∧
      ∀ n : ℕ, 2 ≤ n → C * α ^ n ≤ (dimerMixingTime n (1 / 4) : ℝ) := by sorry

end Mathoverflow168637

end
