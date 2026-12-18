import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLink
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterLive

/-! # Matching an observed ordered pair with the row selected by Separation
The fixed singleton is nonempty. It determines both the validity of
every label at that entry and the comparison needed for activation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit done)
open Force (Pf K Site named valid get ap pad carry comp edge)
open Atoms.EqLogic (active activeDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {r u z c s v A Z x y t : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Read

theorem matchRow (E : Order.EqEnv Γ)
    (k : Pf Γ (op x y r) 24) (o : Pf Γ (op z c r) 24) :
    Pf Γ (.eq x z) 600 ∧ Pf Γ (.eq y c) 600 := by
  let B := op x y r
  let C := op z c r
  have u := ((E.push B).push C).injective (x:=x) (y:=y) (u:=z) (v:=c) (w:=r)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨pad ((u.1.inlineProof (Order.extra B o)).inlineProof k) (by decide),
    pad ((u.2.inlineProof (Order.extra B o)).inlineProof k) (by decide)⟩

theorem moveLabel (E : Order.EqEnv Γ)
    (h : Pf Γ (doubleton s s y) 24) (e : Pf Γ (.eq y c) 600) :
    Pf Γ (doubleton s s c) 1024 := by
  let P := doubleton (0 : Fin 2) 0 1
  have m := E.substitute P (by decide) (d:=600) (two s y) (two s c)
    (Fin.cases (pad (E.refl s) (by decide)) fun _ => e)
  have i : Pf Γ ((doubleton s s y).imp (doubleton s s c)) (600+69+12*depth P) := m
  exact pad (ap i h) (by decide)

theorem clean (E : Order.EqEnv Γ)
    (k : Pf Γ (op x y r) 24) (o : Pf Γ (op z c r) 24)
    (h : Pf Γ (doubleton s s y) 24) (a : Pf Γ (Force.valid w s) 24)
    (b : Pf Γ (named w x) 24) :
    Pf Γ (Decide.Family.entryClauses w.carrier w.names z c) 4096 := by
  obtain ⟨i,j⟩ := matchRow E k o
  let P := doubleton s s c
  have f := Filter.labelValid (w:=w) (z:=c) (E.push P)
    (pad (Order.extra P a) (by decide)) (get List.mem_cons_self)
  have l := f.inlineProof (moveLabel E h j)
  have g := ap (E.mem i (E.refl w.names)) b
  exact pad (g.andI l (of_decide_eq_true rfl)) (by decide)

theorem below (E : Order.EqEnv Γ) (m : Pf Γ (Filter.mark w t c) 24)
    (h : Pf Γ (doubleton s s y) 24) (e : Pf Γ (.eq y c) 600) :
    Pf Γ (edge w t s) 4096 := by
  let P := doubleton s s c
  have l := Filter.link (r:=s) (E.push P) (Order.extra P m) (get List.mem_cons_self)
  exact pad (l.inlineProof (moveLabel E h e)) (by decide)

end Read
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
