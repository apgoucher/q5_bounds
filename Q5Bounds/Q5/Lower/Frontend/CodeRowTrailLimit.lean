import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSyntax

/-! Identify the actual search bound after any sequence of assignments. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def initial : Stage [N,N,N] 3 :=
  ⟨LaverWA0.SetArithmetic.noSlots.bind.bind.bind, top, MatrixEval.registers⟩

namespace Stage

variable {u : Stage B m} {L x : Fin n} {p : P} {j : Nat}

def Limit (u : Stage B m) (f : Fin m → Fin n) (L : Fin n) :=
  ∃ i, u.lim = .bvar i ∧ f (u.slots.bound i) = L

theorem Limit.push (h : u.Limit f L) (x : Fin n) (r : Nat) :
    (u.push r).Limit (Fin.cases x f) L := by
  obtain ⟨i,c,rfl⟩ := h
  refine ⟨.there i,?_,rfl⟩
  change shift u.lim = _
  rw [c]
  rfl

theorem Limit.belowEq (h : u.Limit f L) (x : Fin n) :
    u.below f x = Probe.ltAt x L := by
  obtain ⟨i,c,rfl⟩ := h
  rw [below,c]
  have r : SetArithmetic.formula ArithmeticPath.canonical u.slots.bind
      (RawEndpoint.lt top (shift (.bvar i))) = Probe.ltAt 0 (u.slots.bound i).succ := by
    exact Probe.less u.slots.bind .here (.there i)
  rw [r, Probe.ltAtMap]
  rfl

end Stage

variable {u : Stage B m} {L x : Fin n} {p : P} {j : Nat}

structure Small (Γ : List (HF.Formula n)) (L x : Fin n) (d : Nat) : Prop where
  num : Pf Γ (number x) d
  lt : Pf Γ (Probe.ltAt x L) d

theorem Small.mkFrom (A : DecoderArithmetic.Commutative.Facts Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number L) 512)
    (g : AddSeed.Pf Γ (.mem x L) 48) : Small Γ L x (2^220) :=
  ⟨nx.enlarge (by decide) (by decide),(Probe.ltFrom A nx ny g).enlarge (by decide) le_rfl⟩

theorem Small.map {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r}
    (h : Small Γ L x d) (k : Force.extend g Γ Δ) : Small Δ (g L) (g x) d := by
  have a := Strong.carry k h.num
  have b := Strong.carry k h.lt
  rw [Line.rename_number] at a
  rw [Probe.ltAtMap] at b
  exact ⟨a,b⟩

theorem Stage.pick (lim : u.Limit f L) (h : Small Γ L x e)
    (g : Fits Γ ((u.push j).view (Fin.cases x f) p) d) :
    Fits Γ (u.view f (.ex j p)) (max e d+60) := by
  refine Fits.pad (Stage.some x h.num ?_ g) (by omega)
  rw [lim.belowEq]
  exact h.lt

theorem Stage.check (lim : u.Limit f L)
    (h : Fits (Probe.ltAt 0 L.succ :: number 0 :: Γ.map (rename Fin.succ))
      ((u.push j).view (Fin.cases 0 (Fin.succ ∘ f)) p) d) :
    Fits Γ (u.view f (.all j p)) (d+8) := by
  have q : u.Limit (Fin.succ ∘ f) L.succ := by
    obtain ⟨i,a,rfl⟩ := lim
    exact ⟨i,a,rfl⟩
  apply Stage.every
  rw [q.belowEq]
  exact h

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
