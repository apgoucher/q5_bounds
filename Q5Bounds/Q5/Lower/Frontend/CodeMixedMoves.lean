import Q5Bounds.Q5.Lower.Frontend.CodeMixedLow

/-! # Which indices the swap table must displace. -/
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

open Order.Compose (raw idx indices regularAt renIdx)
open Search.Reflection.Operation.Forward.Joint.LowTag (Cut)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)

def Moves (Γ : List (HF.Formula n)) (S b c p t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ i, Pf Δ (.mem τ (f b)) 0 → Pf Δ (Force.N (.mem τ (f c))) 0 →
      Pf Δ (coordinateF τ) 0 → Pf Δ (.mem i τ) 512 → Pf Δ (used (f p) (f t) τ i) 0 →
      Pf Δ (Switch.moved (f S) τ i) (2^228)

theorem Moves.map (a : Moves Γ S b c p t) (i : Force.extend f Γ Δ) :
    Moves Δ (f S) (f b) (f c) (f p) (f t) := fun k => a (comp i k)

theorem atIndex (h : Hit Γ (raw q) 72) (co : Pf Γ (coordinateF τ) 0)
    (a : Pf Γ (hasF q τ i y u) 60) : Pf Γ (.mem i τ) 512 := by
  have k := h.fields.right.right.atSlot τ
  simp only [rename,renCoord,indices,Line.rename_ex,Line.rename_and,renIdx] at k
  have b : Hit Γ (indices q τ) 123 := k.ap co
  let P := andF (.mem 0 τ.succ) (idx q.succ τ.succ 0)
  have j := added P Γ
  have c := carry j co
  rw [renCoord] at c
  have o := Order.Compose.ordOfReg (regularAt c)
  have x := ((b.opened.right.atSlot i.succ).atSlot y.succ).atSlot u.succ
  have v := Order.Compose.trans o b.opened.left.pf (x.ap (carry j a)).pf
  refine pad (b.elim (p:=.mem i τ) (e:=200) ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (pad v (by decide))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
