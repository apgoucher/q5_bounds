import Q5Bounds.Q5.Lower.Frontend.CodeHeadSpace
import Q5Bounds.Q5.Lower.Frontend.CodeHeadDC

/-! # Bounded representatives at the original head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Power.Recode (positive positiveMap positiveSize consequence consequenceMap consequenceSize)
open Decide
open Atoms.EqLogic (activeDepth included carryIncl)
open Order.Compose (sub)
variable {u c q0 : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

namespace Normal
open GraphCollect.Assemble.Gap.Early.Index.DC.First
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

/-- Translate the unrestricted universal of the forced subset formula
to the child test used by the equality law. -/
theorem asInclusion (A : Foundation.Data Γ w)
    (inc : Pf Γ (F p w.carrier w.order (two y u) (sub 0 1)) d) :
    Pf Γ (included w p y u) (max (d+2) (2^244+24) + 5 + 14) := by
  refine includeVia ?_
  intro m Δ f i t x vt tp act
  unfold sub at inc
  have a := everyAt (by decide +kernel) (carryAt i inc) x
  have b := childMember (A.map i) vt act
  exact pad (applyAt (by decide +kernel) a vt tp b) (by unfold Force.T; omega)

theorem Sheet.atHead (h : Sheet Γ w p y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vp : Pf Γ (Force.valid w p) 512)
    (inc : Pf Γ (F p w.carrier w.order (two y u) (sub 0 1)) d) :
    Pf Γ (eqAt w p y z) (max d (2^247+2^246) + 27) := by
  have i := Force.addContext Γ (included w p y u)
  have a := (h.map i).equal (E.map i) (O.map i) (A.map i) (Graph.carryPair i pair)
    (R.map i) (carryValid i vp) (get List.mem_cons_self)
  apply ((asInclusion A inc).cut a).enlarge _ (by omega)
  have u := Atoms.EqLogic.inclDepth w p y u
  have v := Atoms.EqLogic.eqDepth (w.map id) p y z
  simp only [price,depth,K,id]
  omega

/-- Normalisation retains the actual head p. Supply H once using withSpace,
then reuse it for any number of independent names y and refinements. -/
theorem normalize {rules : List GroundRules.Rule} (ready : GroundRules.Ready Γ rules)
    (paid : rows.rule ∈ rules) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (pair : Order.pairLaw n ∈ Γ) (R : Space Γ w u H)
    (vp : Pf Γ (Force.valid w p) 512)
    (inc : Pf Γ (F p w.carrier w.order (two y u) (sub 0 1)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Sheet Δ (w.map f) (f p) (f y) (f u) (f H) z →
        Pf Δ (sub z (f H)) 512 →
        Pf Δ (eqAt (w.map f) (f p) (f y) z) (max d (2^247+2^246)+27) →
        Pf Δ .bot e) : Pf Γ .bot (e+96) := by
  refine BoundedName.withTable ready paid (args w p y u) H ?_
  intro m Δ f i z table
  have e : f ∘ args w p y u = args (w.map f) (f p) (f y) (f u) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))
  rw [e] at table
  have h : Sheet Δ (w.map f) (f p) (f y) (f u) (f H) z := ⟨table⟩
  have l := carryAt i inc
  rw [SetArithmetic.two_map] at l
  exact go i z h table.subset (h.atHead (E.map i) (O.map i) (A.map i)
    (Graph.carryPair i pair) (R.map i) (carryValid i vp) l)

/-- Every row, not just every activated child, has a check-name
first component and a singleton label below the original head. -/
theorem Sheet.readTag (h : Sheet Γ w p y u H z) (E : Order.EqEnv Γ)
    (ck : Pf Γ (checkAt u B) 0) (mem : Pf Γ (.mem r z) 24)
    (sz : depth Q ≤ 430)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a x c s, Pf Δ (.mem a (f B)) 24 → Pf Δ (checkAt x a) 24 →
        Pf Δ (op x c (f r)) 24 → Pf Δ (doubleton s s c) 24 →
        Pf Δ (Force.valid (w.map f) s) 24 → Pf Δ (edge (w.map f) s (f p)) 24 →
        Pf Δ (rename f Q) d) :
    Pf Γ Q (max 1360 d + 560) := by
  refine read (d:=max 1360 d+48) (h.selected mem) (Order.room sz) ?_
  intro m Δ f i x c s ord tag vs sp act _
  refine readCheck (w:=w.map f) (p:=s) (y:=x) (z:=f u) (B:=f B)
    (E.map i) (carry i ck) (pad act (by decide))
    (Order.room (by rw [depth_rename]; exact sz)) ?_
  intro k Ξ g j a ab ca
  rw [Line.rename_comp]
  exact go (comp i j) a (g x) (g c) (g s) ab ca (carry j ord) (carry j tag)
    (carryValid j vs) (carryEdge j sp)

end Normal
end Q5Bounds.Frontend.SetProof.HeadForcing
end
