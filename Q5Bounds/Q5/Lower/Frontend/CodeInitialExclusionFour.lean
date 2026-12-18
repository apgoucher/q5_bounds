import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPieces

/-! # Reading a forced first failure at one condition

Conjunction is negatively encoded. Each opening can refine the head,
so carry the earlier components to the final head by persistence.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open SetArithmetic (three)
open Force (Pf pad carry comp Site carryValid carryEdge)
open DC.First (tr previous nonemptyF descend chainJoin carryAt)
open Q5Bounds.Choice (solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent
open HeadForcing.Dependent (openBoth)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {C D N p r x t W κ η T q : Fin n} {σ : Fin 3 → Fin n}

theorem readFour {A B J Q : HF.Formula 3}
    (g : First.Guarded A) (jB : First.Guarded B) (jJ : First.Guarded J)
    (h : depth (andF A (andF B (andF J Q))) ≤ 140)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (s : Pf Γ (tr p w.carrier w.order σ (andF A (andF B (andF J Q)))) 120)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q, Pf Δ (.mem q (f w.carrier)) 0 → Pf Δ (entry (f w.order) q (f p)) (2^239+32) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) A) (2^241) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) B) (2^241) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) J) (2^241) →
        Pf Δ (tr q (f w.carrier) (f w.order) (f ∘ σ) Q) (2^241) →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^240)+100) := by
  have h₁ : depth (andF B (andF J Q)) ≤ 140 := by rw [depth_and] at h; omega
  have h₂ : depth (andF J Q) ≤ 140 := by rw [depth_and] at h₁; omega
  have hp : depth A ≤ 140 := by rw [depth_and] at h; omega
  have hn : depth B ≤ 140 := by rw [depth_and] at h₁; omega
  refine pad (openBoth (σ:=σ) (e:=max d (2^239)+50) o vp g h s ?_) (by omega)
  intro m Δ f i u vu up early rest
  refine pad (openBoth (σ:=f ∘ σ)
    (e:=max d (2^239)+25) (o.map i) (pad vu (by decide)) jB h₁ rest ?_) (by omega)
  intro a Ξ r j v vv vu' inh last
  have early' := keep (k:=0) g hp (o.map i) vu j vv vu' early
  have ij := comp i j
  have v' := pad vv (by decide : 0 ≤ 512)
  have vp' := carryValid ij vp
  have vp₁ := chainJoin (o.map ij) vp' (pad (carryValid (w:=w.map f) (f:=r) j vu) (by decide)) v' vu'
    (carryEdge (w:=w.map f) (f:=r) j up)
  refine pad (openBoth (σ:=r ∘ f ∘ σ) (e:=d) (o.map ij) v' jJ h₂ last ?_) (by omega)
  intro b Ω l k q vq qv tot deny
  have e := comp ij k
  have qp := chainJoin (o.map e) (carryValid e vp) (carryValid (w:=w.map (r ∘ f)) (f:=l) k v') (pad vq (by decide))
    qv (carryEdge k (f:=l) (w:=w.map (r ∘ f)) vp₁)
  have first := keep (k:=1500) g hp (o.map ij) vv k vq qv early'
  have second := keep (k:=0) jB hn (o.map ij) vv k vq qv inh
  exact body e q vq (pad qp (by decide)) (pad first (by decide)) (pad second (by decide))
    (pad tot (by decide)) (pad deny (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
