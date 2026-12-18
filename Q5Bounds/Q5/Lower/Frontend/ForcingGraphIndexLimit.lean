import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewBase

/-! # Contribution bounds for the three graph recursions

Four unions of the graph give a set B containing every member of every
output v. A rank contribution is either a member of B or v itself.
A level contribution is a subset of v. Both kinds lie in B ∪ 𝒫(B).
For a check name the contribution is the pair (v, ∅), which lies
in 𝒫(𝒫(𝒫(B))). Each bound uses two further set operations. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf pad get ap carry comp)
open Order.Compose (Hit Goal done sub iffF)
open Decide.Graph (casesOr)
open Atoms.Equation (join joinIntro Covers)
open FirstHead (pow)
open FirstHead.CheckLow.Build (subOfEntry)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U B A D F x y z v : Fin n} {k : Operation}

private def extraBounds (k : Operation) (B A D F : Fin n) : HF.Formula n × HF.Formula n :=
  match k with
  | .check => (pow A D, pow D F)
  | _ => (doubleton B A D, join D F)

structure Bound (k : Operation) (Γ : List (HF.Formula n)) (U B A D F : Fin n) : Prop where
  cover : Covers Γ U B
  power : Pf Γ (pow B A) 0
  first : Pf Γ (extraBounds k B A D F).1 0
  second : Pf Γ (extraBounds k B A D F).2 0

theorem Bound.map (a : Bound k Γ U B A D F) (i : Force.extend f Γ Δ) :
    Bound k Δ (f U) (f B) (f A) (f D) (f F) := by
  cases k <;> exact ⟨Covers.map a.cover i,carry i a.power,carry i a.first,carry i a.second⟩

private theorem viaPower (E : Order.EqEnv Γ) (p : Pf Γ (pow B A) 0)
    (d₁ : Pf Γ (doubleton B A D) 0) (d₂ : Pf Γ (join D F) 0)
    (s : Pf Γ (sub z B) d) : Pf Γ (.mem z F) (max d 80+38) := by
  have t : Hit Γ (iffF (.mem z A) (sub z B)) 2 :=
    (Hit.mk p (of_decide_eq_true rfl)).atSlot z
  exact pad (joinIntro d₂ (E.rightMem (pad d₁ (by decide))) (ap t.right.pf s))
    (by omega)

private theorem Bound.tagged (a : Bound k Γ U B A D F) (E : Order.EqEnv Γ)
    (r : Hit Γ (entry U y v) 24) (h : Hit Γ (tag k v z) 24) :
    Pf Γ (.mem z F) 568 := by
  have u : Hit Γ (sub v B) 341 := ⟨subOfEntry E a.cover r,of_decide_eq_true rfl⟩
  cases k with
  | check =>
    have b : FirstHead.CheckLow.Build.Bound Γ U B A D F :=
      ⟨a.cover,a.power,a.first,a.second⟩
    exact b.tag E r h
  | rank =>
    change Hit Γ (orF (.mem z v) (.eq z v)) 24 at h
    have left : Pf (.mem z v :: Γ) (.mem z F) 381 :=
      joinIntro (Order.extra _ a.second)
        (Order.extra _ (E.leftMem (pad a.first (by decide)))) (u.atSlot z).start.pf
    have right : Pf (.eq z v :: Γ) (.mem z F) 380 := by
      have T := E.push (.eq z v)
      have q : Pf (.eq z v :: Γ) (.eq z v) 0 := get List.mem_cons_self
      exact ap (T.mem (T.symm q) (T.refl F)) (Order.extra _ (viaPower E a.power a.first a.second u.pf))
    exact pad (casesOr h (of_decide_eq_true rfl) left right) (by decide)
  | level =>
    change Hit Γ (sub z v) 24 at h
    have s : Pf Γ (sub z B) 350 :=
      (done (ap (Order.extra _ u.fresh.pf) h.fresh.start.pf)).imp.all (of_decide_eq_true rfl)
    exact pad (viaPower E a.power a.first a.second s) (by decide)

theorem Bound.contains (a : Bound k Γ U B A D F) (E : Order.EqEnv Γ)
    (h : Hit Γ (reason k U x z) 0) : Pf Γ (.mem z F) 664 := by
  let P := andF (.mem 0 x.succ) (value k U.succ 0 z.succ)
  let Q := andF (entry U.succ.succ 1 0) (tag k 0 z.succ.succ)
  have i := comp (Order.added P Γ) (Order.added Q _)
  have b := h.opened.right
  have t := (a.map i).tagged (y:=1) (v:=0) (z:=z.succ.succ) (E.map i)
    b.opened.left b.opened.right
  exact h.elim (e:=616) (b.elim (e:=568) (done t)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
