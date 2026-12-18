import Q5Bounds.Q5.Lower.Frontend.CodeForceRelated

/-! # Simultaneous substitution of forced equals

Each recursive proof gives an implication. In the arrow case this keeps
the cost of the two recursive proofs under a maximum, even though the
antecedent and consequent are used successively. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

open private CodeInduction.Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private theorem link {z : Nat} (small : depth u ≤ 2^246)
    (body : Pf (tr w p σ u :: Γ) (tr w p τ u) z) :
    Pf Γ ((tr w p σ u).imp (tr w p τ u)) (z+2) := by
  have a : depth (tr w p σ u) ≤ 86+4*depth u := CodeInduction.Line.Ground.depth_bound ..
  have b : depth (tr w p τ u) ≤ 86+4*depth u := CodeInduction.Line.Ground.depth_bound ..
  apply body.impI.enlarge _ le_rfl
  rw [price,depth]
  unfold K; omega

private theorem fit {u : HF.Formula r} (s : depth u ≤ 2^246) : depth u ≤ B+4 :=
  s.trans (by decide)

theorem Related.transfer (a : Related Γ w p σ τ h) (laws : Laws Γ w)
    (eqs : Congruence Γ w) (large : 2^249 ≤ h) (v : Pf Γ (valid w p) (T+64))
    (small : depth u ≤ 2^246) :
    Pf Γ ((tr w p σ u).imp (tr w p τ u)) (h+32+32*depth u) := by
  induction u generalizing n h with
  | bot =>
    exact pad (link (Γ:=Γ) (w:=w) (p:=p) (σ:=σ) (τ:=τ) (z:=0) small
      (get List.mem_cons_self)) (by omega)
  | eq i j =>
    have c := eqs.here.trans v (a.second i) (a.first i) (a.second j)
    have b := eqs.here.trans v (a.first i) (a.first j) (a.second j)
    let E := eqAt w p (σ i) (σ j)
    have s : Pf (E :: Γ) E 0 := get List.mem_cons_self
    have t := ap (ap (b.weaken (Θ:=E :: Γ) (fun _ g => .tail _ g)) s)
      ((a.go j).weaken (fun _ g => .tail _ g))
    have z := ap ((ap c (a.back i)).weaken (fun _ g => .tail E g)) t
    exact pad (link (w:=w) (p:=p) (σ:=σ) (τ:=τ) small z) (by omega)
  | mem i j =>
    have c := eqs.here.mem v (a.first i) (a.second i) (a.first j) (a.second j)
    exact pad (ap (ap c (a.go i)) (a.go j)) (by omega)
  | imp b c ih jh =>
    let D := tr w p σ (.imp b c) :: Γ
    have i : extend id Γ D := addContext _ _
    have j := intoBelow D w p τ b
    have k := comp i j
    have u := topValid D w p τ b
    have e := topEdge D w p τ b
    have u' := pad u (Nat.le_add_right T 64)
    have g := (a.map k).below (laws.map k) large (carryValid k v)
      u' (pad e (Nat.le_add_right T 64))
    have left := ih g.flip (laws.map k) (eqs.map k) (by omega) u'
      (by rw [depth] at small; omega)
    have right := jh g (laws.map k) (eqs.map k) (by omega) u'
      (by rw [depth] at small; omega)
    have f : Pf D (tr w p σ (.imp b c)) 0 := get List.mem_cons_self
    have arg := ap left (topForced D w p τ b)
    have body := mp (fit small) (carryTr j f) (pad u (by unfold T; omega))
      (pad e (by unfold T; omega)) arg
    have result := impI (Γ:=D) (p:=p) (σ:=τ) (fit small) (ap right body)
    exact pad (link (σ:=σ) (τ:=τ) small result) (by rw [depth]; unfold T; omega)
  | all b ih =>
    let D := tr w p σ (.all b) :: Γ
    have i : extend id Γ D := addContext _ _
    have j := intoBinder D w
    have k := comp i j
    have g := (a.add (tr w p σ (.all b))).fresh (eqs.map i) large (carryValid i v)
    have b' := ih g (laws.map k) (eqs.map k) large (carryValid k v)
      (by rw [depth] at small; omega)
    have f : Pf D (tr w p σ (.all b)) 0 := get List.mem_cons_self
    have arg := allE (fit small) (carryTr j f) (topName D w)
    have result := allI (Γ:=D) (p:=p) (σ:=τ) (fit small) (ap b' arg)
    exact pad (link (σ:=σ) (τ:=τ) small result) (by rw [depth]; unfold T; omega)

/-- A single direction of equality in every slot suffices. Repetitions
in either list and quantifiers in the body are allowed. -/
theorem substitute (laws : Laws Γ w) (eqs : Congruence Γ w)
    (small : depth u ≤ 2^246) (v : Pf Γ (valid w t) (T+64))
    (liveσ : ∀ i, Pf Γ (named w (σ i)) (T+64)) (liveτ : ∀ i, Pf Γ (named w (τ i)) (T+64))
    (eq : ∀ i, Pf Γ (tr w t (two (σ i) (τ i)) (.eq 0 1)) (2^248))
    (h : Pf Γ (tr w t σ u) (2^248)) : Pf Γ (tr w t τ u) (2^252) := by
  have a := eqs.relate v liveσ liveτ eq
  exact pad (ap (a.transfer laws eqs le_rfl v small) h) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
