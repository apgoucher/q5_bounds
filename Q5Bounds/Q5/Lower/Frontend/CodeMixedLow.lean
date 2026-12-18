import Q5Bounds.Q5.Lower.Frontend.CodeMixedBase
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalFixed
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeApply
import Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare

/-! # A matched row of the image lies in the original cut at a low coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
open Order.Compose (raw memOfIn ordOfReg)

private theorem fixedArgument (k : Cut Γ p c L r) (fix : Pf Γ (fixes F L) (2^224))
    (fn : Pf Γ (functional F) 0) (old : Pf Γ (.mem w L) 0)
    (row : Pf Γ (rowF w τ i y a) 0) (pair : Pf Γ (entry F a u) 0) :
    Pf Γ (.eq a u) (2^224+9) := by
  have m := (Diagonal.lowRowParts k.low (pad old (by decide)) row).right (of_decide_eq_true rfl)
  have z : Pf Γ ((HF.Formula.mem a L).imp (entry F a a)) (2^224+2) :=
    (fix.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  have uni : Pf Γ (uniqueAt F a) 2 := (fn.allE a).enlarge (of_decide_eq_true rfl) le_rfl
  exact uniqueUse uni (ap z m) (pad pair (by decide))

theorem low (k : Cut Γ p c L r) (ext : Ext Γ) (fix : Pf Γ (fixes F L) (2^224))
    (fn : Pf Γ (functional F) 0) (table : Pf Γ (Table.defines S M b c p t) 0)
    (rq : Hit Γ (raw q) 72) (lt : Pf Γ (.mem τ c) 0)
    (wm : Pf Γ (.mem w q) 24) (row : Pf Γ (rowF w τ i y a) 24)
    (vm : Pf Γ (.mem v p) 0) (src : Pf Γ (rowF v τ j y u) 0)
    (sw : Pf Γ (swap S τ i j) 0) (pair : Pf Γ (entry F a u) 0) :
    Pf Γ (.mem w r) (2^225) := by
  have e := k.low.ground.equality
  have ins := Order.Compose.Joint.earlyRow k.low rq lt ⟨row,of_decide_eq_true rfl⟩ wm
  have old := memOfIn k.low.layer.unif k.low.lev ins
  let A := HF.Formula.mem w L
  let B := rowF w τ i y a
  have h := comp (plusHyp Γ A) (plusHyp (A :: Γ) B)
  have eqA := fixedArgument (a:=a) (u:=u) (w:=w) (τ:=τ) (i:=i) (y:=y) (F:=F) (k.map h)
    (extra B (extra A fix)) (extra B (extra A fn)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra B (extra A pair))
  have aa := cite (Q:=.eq a u) old (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite (Q:=.eq a u) (extra A row) (of_decide_eq_true rfl) (of_decide_eq_true rfl) eqA)
  have ij := Table.low (τ:=τ) (i:=i) (j:=j) e table (pad lt (by decide)) (pad sw (by decide))
  have eq := rowsEq (d:=2^224+20) e ext (pad row (by decide)) (pad src (by decide))
    (pad (e.refl τ) (by decide)) (pad ij (by decide)) (pad (e.refl y) (by decide)) (pad aa (by decide))
  have wp := ap (e.mem (e.symm eq) (e.refl p)) vm
  exact pad (k.desc.put wp (pad ins (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
