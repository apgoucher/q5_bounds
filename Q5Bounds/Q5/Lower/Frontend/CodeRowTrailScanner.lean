import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRegisters
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLift
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailObtain

/-! # Both positive pairing comparisons of the search

All numerical premises have height zero in the extended context. The
resulting proof may therefore use the arithmetic rules at their own
rank. Instantiating its input list gives the required search proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open Strong (Pf get)
open Loaded (loaded)
open MatrixEval.RejectPath (flag)
variable {n : Nat} {Γ : List (HF.Formula n)}

theorem comparisons : Comparisons := by
  constructor
  · intro n m Γ B u f x y z c a b A ready i j k nx ny nz g
    let rows := [number x, number y, number z, pairF x y z]
    have e : Force.extend id Γ (rows ++ Γ) :=
      fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
    have row (j : Fin 4) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
      AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
    have out := readOne (A.map e) ready i j k (row 0) (row 1) (row 2) (row 3)
    refine out.supplyAll (e:=0) le_rfl ?_
    simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨nx,ny,nz,g,fun _ hz => get hz⟩
  · intro n Γ L Z X l D M i h k v t A ni nh nk nv nt inner outer
    let rows := [number h,number k,number v,number t,number i,pairF k v t,pairF h t i]
    have e : Force.extend id Γ (rows ++ Γ) :=
      fun p hp => List.mem_append_right _ (Force.sameContext Γ p hp)
    have row (j : Fin 7) : AddSeed.Pf (rows ++ Γ) (rows.get j) 0 :=
      AddSeed.get (List.mem_append_left Γ (List.get_mem rows j))
    let f := Probe.pack v k h i M D l L Z X
    have ready : Prepared loaded :=
      (((((((Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
    have out := readTwo (f:=f) (c:=5) (j:=6) (a:=7) (b:=8) (z:=i) (h:=h) (x:=k) (y:=v)
      (t:=t) (A.map e) ready ⟨.there (.there (.there .here)),rfl,rfl⟩
      ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
      (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6)
    refine out.supplyAll (e:=0) le_rfl ?_
    simp only [rows,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨nh,nk,nv,nt,ni,inner,outer,fun _ hz => get hz⟩

theorem scanner (ar : Flag.Arithmetic) : Probe.Shared :=
  fromLifted (comparisonsLifted ar comparisons)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
