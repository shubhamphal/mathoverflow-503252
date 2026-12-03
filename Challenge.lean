module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace Mathoverflow503252

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, x k * y k

def halfspacePolytope {n N : ℕ} (X : Fin N → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin N, dot x (X i) ≤ 1}

def IsPolytopeVertex {n : ℕ} (P : Set (Fin n → ℝ)) (v : Fin n → ℝ) : Prop :=
  v ∈ P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
    t • x + (1 - t) • y = v → x = v ∧ y = v

def IsPolytopeEdge {n : ℕ} (P : Set (Fin n → ℝ)) (u v : Fin n → ℝ) : Prop :=
  IsPolytopeVertex P u ∧ IsPolytopeVertex P v ∧ u ≠ v ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ t : ℝ, 0 < t → t < 1 →
      t • x + (1 - t) • y ∈ segment ℝ u v → x ∈ segment ℝ u v ∧ y ∈ segment ℝ u v

def polytopeVertices {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {v | IsPolytopeVertex P v}

def polytopeSkeleton {n : ℕ} (P : Set (Fin n → ℝ)) : SimpleGraph (polytopeVertices P) where
  Adj u v := IsPolytopeEdge P u.1 v.1
  symm := ⟨fun u v h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, fun x hx y hy t ht0 ht1 hm =>
      ⟨segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).1,
       segment_symm ℝ u.1 v.1 ▸ (h.2.2.2 x hx y hy t ht0 ht1 (segment_symm ℝ v.1 u.1 ▸ hm)).2⟩⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

noncomputable def vertexBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Set.toFinite {w : V | w ∉ S ∧ ∃ u ∈ S, G.Adj u w}).toFinset

noncomputable def openNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V :=
  (Set.toFinite {w : V | ∃ u ∈ S, G.Adj u w}).toFinset

noncomputable def edgeBoundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  (Set.toFinite {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2}).toFinset

def IsVertexExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    c * (S.card : ℝ) ≤ ((vertexBoundary G S).card : ℝ)

def IsOpenNbhdExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε d : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    d * (S.card : ℝ) ≤ ((openNeighborhood G S).card : ℝ)

def IsEdgeExpander {V : Type*} [Fintype V] (G : SimpleGraph V) (ε c : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) →
    c * (S.card : ℝ) ≤ ((edgeBoundary G S).card : ℝ)

def IsRegularGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ u : V, (Set.toFinite {w : V | G.Adj u w}).toFinset.card = d

def IsPolytopeVertexExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε c : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsVertexExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε c

def IsPolytopeOpenNbhdExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε d : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsOpenNbhdExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε d

def IsPolytopeEdgeExpander {n : ℕ} (P : Set (Fin n → ℝ)) (ε c : ℝ) : Prop :=
  ∃ hfin : (polytopeVertices P).Finite,
    (1 : ℝ) ≤ ε * (@Fintype.card (polytopeVertices P) hfin.fintype : ℝ) ∧
      @IsEdgeExpander (polytopeVertices P) hfin.fintype (polytopeSkeleton P) ε c

noncomputable def gaussianHalfspaceMeasure (n N : ℕ) : Measure (Fin N → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin n => gaussianReal 0 1))

noncomputable def stdNormalCDF (h : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Iic h)

noncomputable def vertexCount {n N : ℕ} (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card (polytopeVertices (halfspacePolytope X))

noncomputable def equatorialNegCount {n N : ℕ} (h : 0 < n) (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {v : Fin n → ℝ | IsPolytopeVertex (halfspacePolytope X) v ∧ v ⟨0, h⟩ < 0}

noncomputable def equatorialEdgeCutCount {n N : ℕ} (h : 0 < n) (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {p : (Fin n → ℝ) × (Fin n → ℝ) |
    IsPolytopeEdge (halfspacePolytope X) p.1 p.2 ∧ p.1 ⟨0, h⟩ < 0 ∧ 0 ≤ p.2 ⟨0, h⟩}

def InAngularWedge {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (v : Fin n → ℝ) : Prop :=
  0 < v ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ∧
    Real.cos (2 * Real.pi / (m : ℝ)) * v ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ <
      Real.sin (2 * Real.pi / (m : ℝ)) * v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩

noncomputable def wedgeVertexCount {n N : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {v : Fin n → ℝ | IsPolytopeVertex (halfspacePolytope X) v ∧ InAngularWedge hn m v}

noncomputable def wedgeEdgeCutCount {n N : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {p : (Fin n → ℝ) × (Fin n → ℝ) |
    IsPolytopeEdge (halfspacePolytope X) p.1 p.2 ∧
      InAngularWedge hn m p.1 ∧ ¬ InAngularWedge hn m p.2}

noncomputable def wedgeVertexBoundaryCount {n N : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (X : Fin N → Fin n → ℝ) : ℕ :=
  Nat.card {w : Fin n → ℝ |
    IsPolytopeVertex (halfspacePolytope X) w ∧ ¬ InAngularWedge hn m w ∧
      ∃ u : Fin n → ℝ, IsPolytopeEdge (halfspacePolytope X) u w ∧ InAngularWedge hn m u}

theorem shell_nonexpander_prob_bound {n N : ℕ} (hn : 2 ≤ n)
    (hL : 400 * (n : ℝ) ≤ Real.log (N : ℝ)) :
    ENNReal.ofReal (1 - 3 / Real.log (N : ℝ) ^ (1 / 8 : ℝ)) ≤
      gaussianHalfspaceMeasure n N
        {X : Fin N → Fin n → ℝ |
          IsCompact (halfspacePolytope X) ∧
          (∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
            (polytopeSkeleton (halfspacePolytope X)).Connected ∧
            @IsRegularGraph _ hfin.fintype (polytopeSkeleton (halfspacePolytope X)) n ∧
            (1 / 5 : ℝ) * (Real.log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
              (@Fintype.card _ hfin.fintype : ℝ) ∧
            (@Fintype.card _ hfin.fintype : ℝ) ≤ (40 * Real.log (N : ℝ)) ^ n ∧
            ∃ u v : polytopeVertices (halfspacePolytope X),
              (1 / 5 : ℝ) * (Real.log (N : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) ≤
                ((polytopeSkeleton (halfspacePolytope X)).dist u v : ℝ)) ∧
          (∀ ε c : ℝ, 0 < ε → ε ≤ 1 / 2 →
            40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (N : ℝ)) ≤
              ε * Real.log (N : ℝ) ^ (1 / 4 : ℝ) →
            40 * (n : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (N : ℝ)) /
              (ε * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) ≤ c →
            ¬ IsPolytopeVertexExpander (halfspacePolytope X) ε c ∧
            ¬ IsPolytopeOpenNbhdExpander (halfspacePolytope X) ε (1 + c) ∧
            ¬ IsPolytopeEdgeExpander (halfspacePolytope X) ε ((n : ℝ) * c))} := sorry
theorem fixed_dim_nonexpander_tendsto (n : ℕ) (hn : 2 ≤ n) {ε c : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hc : 0 < c) :
    Tendsto (fun N : ℕ => gaussianHalfspaceMeasure n N
      {X : Fin N → Fin n → ℝ |
        IsCompact (halfspacePolytope X) ∧
        (∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
          (1 : ℝ) ≤ ε * (@Fintype.card _ hfin.fintype : ℝ) ∧
          (polytopeSkeleton (halfspacePolytope X)).Connected ∧
          @IsRegularGraph _ hfin.fintype (polytopeSkeleton (halfspacePolytope X)) n) ∧
        ¬ IsPolytopeVertexExpander (halfspacePolytope X) ε c ∧
        ¬ IsPolytopeOpenNbhdExpander (halfspacePolytope X) ε (1 + c) ∧
        ¬ IsPolytopeEdgeExpander (halfspacePolytope X) ε c})
      atTop (𝓝 1) := sorry
theorem joint_high_dim_nonexpander_tendsto (nSeq NSeq : ℕ → ℕ)
    (hn2 : ∀ k, 2 ≤ nSeq k) (hntop : Tendsto nSeq atTop atTop)
    (hL_ev : ∀ᶠ k in atTop, 400 * (nSeq k : ℝ) ≤ Real.log (NSeq k : ℝ))
    (hrate : Tendsto (fun k =>
      (nSeq k : ℝ) ^ (5 / 4 : ℝ) * Real.log (40 * Real.log (NSeq k : ℝ)) /
        Real.log (NSeq k : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0))
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hc : 0 < c) :
    Tendsto (fun k : ℕ => gaussianHalfspaceMeasure (nSeq k) (NSeq k)
      {X : Fin (NSeq k) → Fin (nSeq k) → ℝ |
        IsCompact (halfspacePolytope X) ∧
        (∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
          (1 : ℝ) ≤ ε * (@Fintype.card _ hfin.fintype : ℝ) ∧
          (polytopeSkeleton (halfspacePolytope X)).Connected ∧
          @IsRegularGraph _ hfin.fintype (polytopeSkeleton (halfspacePolytope X)) (nSeq k)) ∧
        ¬ IsPolytopeVertexExpander (halfspacePolytope X) ε c ∧
        ¬ IsPolytopeOpenNbhdExpander (halfspacePolytope X) ε (1 + c)})
      atTop (𝓝 1) := sorry
theorem mathoverflow_503252 :
    ¬ ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < c ∧
      ∀ nSeq NSeq : ℕ → ℕ,
        (∀ k, 2 ≤ nSeq k) →
        Tendsto nSeq atTop atTop →
        Tendsto (fun k => (NSeq k : ℝ) / (nSeq k : ℝ)) atTop atTop →
        ∃ᶠ k in atTop,
          (1 / 2 : ℝ≥0∞) ≤ gaussianHalfspaceMeasure (nSeq k) (NSeq k)
            {X | IsPolytopeVertexExpander (halfspacePolytope X) ε c} := sorry
theorem expected_vertex_count_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N =
      (Nat.choose N n : ℝ) * Real.sqrt (2 * (n : ℝ) / Real.pi) *
        ∫ h in Set.Ioi (0 : ℝ),
          Real.exp (-(n : ℝ) * h ^ 2 / 2) * stdNormalCDF h ^ (N - n) := sorry
theorem equatorial_neg_count_eq (n N : ℕ) (hn : 0 < n) :
    ∫ X, (equatorialNegCount hn X : ℝ) ∂gaussianHalfspaceMeasure n N =
      (1 / 2 : ℝ) * ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N := sorry
theorem equatorial_vertex_recurrence (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N =
      (2 / Real.sqrt (n : ℝ)) * (Nat.choose N (n - 1) : ℝ) *
        (((n - 1 : ℕ) : ℝ) *
          (∫ h in Set.Ioi (0 : ℝ),
            h * Real.exp (-((n - 1 : ℕ) : ℝ) * h ^ 2 / 2) *
              stdNormalCDF h ^ (N - n + 1)) -
          (1 / 2 : ℝ) ^ (N - n + 1)) := sorry
theorem equatorial_cut_ratio_tendsto {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (n N : ℕ) (hn : 2 ≤ n), K * (n : ℝ) ≤ (N : ℝ) →
      let h0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
      |Real.sqrt ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ((N : ℝ) / (n : ℝ))) *
        ((∫ X, (equatorialEdgeCutCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) /
          (∫ X, (equatorialNegCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N)) -
        1 / Real.sqrt Real.pi| < η := sorry
theorem wedge_cut_ratio_bound :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (n N m : ℕ) (hn : 2 ≤ n), 3 ≤ m → K * (n : ℝ) ≤ (N : ℝ) →
      ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N =
        (1 / (m : ℝ)) * ∫ X, (vertexCount X : ℝ) ∂gaussianHalfspaceMeasure n N ∧
      0 < ∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N ∧
      (∫ X, (wedgeVertexBoundaryCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) ≤
      (∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) ∧
      (∫ X, (wedgeEdgeCutCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) /
        (∫ X, (wedgeVertexCount hn m X : ℝ) ∂gaussianHalfspaceMeasure n N) ≤
        2 * (m : ℝ) /
          Real.sqrt ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log ((N : ℝ) / (n : ℝ))) := sorry
theorem linear_regime_conductance_bound (n N : ℕ) (hn : 2 ≤ n) (hN : 12 * n ≤ N) :
    let h0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
    0 < ∫ X, (equatorialNegCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N ∧
    (∫ X, (equatorialEdgeCutCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) /
      ((n : ℝ) * ∫ X, (equatorialNegCount h0 X : ℝ) ∂gaussianHalfspaceMeasure n N) ≤
      3 / (n : ℝ) := sorry
theorem prob_bounded_eq_wendel (n N : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (gaussianHalfspaceMeasure n N).real
      {X : Fin N → Fin n → ℝ | Bornology.IsBounded (halfspacePolytope X)} =
      1 - (∑ k ∈ Finset.range n, (Nat.choose (N - 1) k : ℝ)) / (2 : ℝ) ^ (N - 1) := sorry
theorem simplex_conditional_expander (n : ℕ) (hn : 2 ≤ n) :
    (gaussianHalfspaceMeasure n (n + 1)).real
      {X : Fin (n + 1) → Fin n → ℝ | Bornology.IsBounded (halfspacePolytope X)} =
      1 / (2 : ℝ) ^ n ∧
    ∀ᵐ X ∂gaussianHalfspaceMeasure n (n + 1),
      Bornology.IsBounded (halfspacePolytope X) →
        ∃ hfin : (polytopeVertices (halfspacePolytope X)).Finite,
          @Fintype.card _ hfin.fintype = n + 1 ∧
          polytopeSkeleton (halfspacePolytope X) = ⊤ ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
            @IsVertexExpander _ hfin.fintype (polytopeSkeleton (halfspacePolytope X))
              ε ((1 - ε) / ε) ∧
            @IsEdgeExpander _ hfin.fintype (polytopeSkeleton (halfspacePolytope X))
              ε ((1 - ε) * ((n + 1 : ℕ) : ℝ)) := sorry

end Mathoverflow503252
