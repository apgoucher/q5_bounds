import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierLevels

/-! # The rank support bound is unchanged

The covering law supplies an origin for an arbitrary image member. Reverse
the match to place its origin inside the test level. Apply the original
bound there and transport the result in the forward direction. Both
transports work at every ordinal, even above the high stage.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open Order.Compose (renIn ordOfReg inOfMem)
open Q5Bounds.Theory (ordinalFormula)
variable {t p q w v ν : Fin n}

open Order.Compose (trans ordinalDown renOrd renRank ranks)
open GraphKit.Orders (regularF)
open Order.Compose.Rank (carryIn)

private theorem Data.below (a : Data Γ b M F S) (tb : Pf Γ (.mem t b) 24) :
    Total.Below Γ F t := by
  intro m Δ f i β x v l
  have h := trans (ordOfReg (a.high.map i).reg) (t:=f t) (carry i tb) v
  have k := carry i a.levels
  rw [Total.renAll] at k
  have j := (Hit.mk k ((Total.allSize ..).trans (by decide))).atSlot β
  rw [Total.renStepAt] at j
  exact pad (Total.useAt (j.ap h) l) (by decide)

theorem Data.memberAt (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 512)
    (hi : Pf Γ (inLevelF y b) (2^130)) (src : Pf Γ (inLevelF x t) 48)
    (m : Pf Γ (member .condition F S x y) 24) :
    Pf Γ (inLevelF y t) (2^241+20) := by
  refine a.byLevel o (pad src (by decide)) hi ?_
  let A := HF.Formula.mem t b
  have k := a.map (plusHyp Γ A)
  have tb : Pf (A :: Γ) A 24 := get List.mem_cons_self
  exact pad (memberRank k.high k.ext tb k.pairs k.sw (k.below tb) k.fn
    (extra A src) (extra A m)) (by decide)

private theorem Data.rowBound (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 48)
    (nt : Pf Γ (.mem ν t) 24) (k : Hit Γ (Order.Compose.rank q t ν) 24)
    (e : Pf Γ (entry F q p) 0) (u : Pf Γ (.mem x q) 24) (v : Pf Γ (.mem y p) 0)
    (m : Pf Γ (member .condition F S x y) 24) (i : Pf Γ (inLevelF y t) 0) :
    Pf Γ (inLevelF y ν) (2^242) := by
  have endpoint := a.endpoints e
  have ho := ordOfReg a.high.reg
  have l := NameChild.down a.high.ground ho endpoint.1 u
  have r := NameChild.down a.high.ground ho endpoint.2 v
  have back := reverse a.sw a.rev m
  let A := member .condition F S y x
  have left := (a.map (plusHyp Γ A)).memberAt (pad (extra A o) (by decide))
    (pad (extra A l) (by decide)) (pad (extra A i) (by decide)) (get List.mem_cons_self)
  have old := cite back ((depMember ..).trans (by decide)) ((dep_in ..).trans (by decide)) left
  have spec := k.atSlot x
  simp only [rename,renIn] at spec
  have bound := ((spec.ap u).ap old).pf
  let B := inLevelF x ν
  have new := (a.map (plusHyp Γ B)).memberAt
    (pad (extra B (ordinalDown o nt)) (by decide)) (pad (extra B r) (by decide))
    (get List.mem_cons_self) (extra B m)
  exact pad (cite bound ((dep_in ..).trans (by decide)) ((dep_in ..).trans (by decide)) new)
    (by decide)

private theorem Data.point (a : Data Γ b M F S) (o : Pf Γ (ordinalFormula t) 48)
    (nt : Pf Γ (.mem ν t) 24) (k : Hit Γ (Order.Compose.rank q t ν) 24)
    (e : Pf Γ (entry F q p) 0) (v : Pf Γ (.mem y p) 0) (i : Pf Γ (inLevelF y t) 0) :
    Pf Γ (inLevelF y ν) (2^242+48) := by
  have h := backward (readCovers a.sw.eq a.desc (pad e (by decide))) (pad v (by decide))
  let A := andF (.mem 0 q.succ) (member .condition F.succ S.succ 0 y.succ)
  have u := Hit.mk h (by
    have t := depMember .condition F.succ S.succ 0 y.succ
    simp only [depth_ex,depth_and,depth]; omega)
  have j := Order.added A Γ
  have o' := carry j o
  rw [renOrd] at o'
  have k' := k.map j
  rw [renRank] at k'
  refine u.elim (e:=2^242) ?_ ((dep_in ..).trans (by decide))
  rw [renIn]
  exact done ((a.map j).rowBound (p:=p.succ) (x:=0) o' (carry j nt) k'
    (carry j e) u.opened.left.pf (carry j v) u.opened.right.pf (carryIn j i))

private theorem Data.support (a : Data Γ b M F S) (e : Pf Γ (entry F q p) 0)
    (o : Pf Γ (ordinalFormula t) 48) (nt : Pf Γ (.mem ν t) 24)
    (k : Hit Γ (Order.Compose.rank q t ν) 24) :
    Goal Γ (Order.Compose.rank p t ν) (2^242+56) := by
  let U := HF.Formula.mem 0 p.succ
  let V := inLevelF 0 t.succ
  let Δ := V :: U :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ z =>
    .tail _ (.tail _ (List.mem_map_of_mem z))
  have k' := k.map i
  rw [renRank] at k'
  have o' := carry i o
  rw [renOrd] at o'
  have z := (a.map i).point (p:=p.succ) (y:=0) o' (carry i nt) k' (carry i e)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done z).imp.imp.all

theorem Data.ranksAt (a : Data Γ b M F S) (i : Force.extend f Γ Δ)
    (q p t : Fin m) (e : Pf Δ (entry (f F) q p) 0) (_ : Pf Δ (raw q) 72)
    (reg : Pf Δ (regularF t) 0) (k : Hit Δ (ranks q t) 123) :
    Goal Δ (ranks p t) (29*Force.T) := by
  let P := andF (.mem 0 t.succ) (Order.Compose.rank q.succ t.succ 0)
  have l := Order.added P Δ
  have o := carry l (ordOfReg (pad reg (by decide)))
  rw [renOrd] at o
  have z := (a.map (comp i l)).support (q:=q.succ) (p:=p.succ) (ν:=0)
    (carry l e) o k.opened.left.pf k.opened.right
  refine Goal.raise (k.elim (p:=ranks p t) (e:=2^242+92) ?_) (by decide)
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  apply Goal.witness (P:=andF (.mem 0 t.succ.succ) (Order.Compose.rank p.succ.succ t.succ.succ 0)) 0
  rw [Line.rename_and,renRank]
  exact (done k.opened.left.pf).leftRight z

theorem Data.bounds (a : Data Γ b M F S)
    (indicesAt : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q p t, Pf Δ (entry (f F) q p) 0 → Pf Δ (raw q) 72 → Pf Δ (coordinateF t) 0 →
      Hit Δ (Order.Compose.indices q t) 123 → Goal Δ (Order.Compose.indices p t) (29*Force.T)) :
    Bounds Γ F := ⟨a.ranksAt,indicesAt⟩

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
