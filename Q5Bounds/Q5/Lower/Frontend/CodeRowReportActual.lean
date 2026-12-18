import Q5Bounds.Q5.Lower.Frontend.CodeRowReportTag

/-! # The local rejection test under the registered row assumptions

Only arithmetic sentences and the seed are needed. There is no
region hypothesis in this eight-slot context. The test can be
emitted after arbitrary extensions of the marked trail. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open MP.Witness.Reach (Base)
open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

theorem actualBase : Base (premises MP.laws) := by
  have c (u) (hu : u ∈ NumberSetup.seed :: MP.laws) :
      Order.closed 8 u ∈ premises MP.laws := by
    apply List.mem_append_right
    change _ ∈ (NumberSetup.seed :: MP.laws).map (Order.closed 8)
    exact List.mem_map_of_mem hu
  refine ⟨?_, c⟩
  have v := Commutative.rowFacts (Ξ:=Commutative.rowTheory 5) (fun _ i => i)
  apply v.map (f:=fun _ => 0)
  intro p hp
  change p ∈ (NumberSetup.seed :: arithmeticLaws).map (Order.closed 5) at hp
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp hp
  rw [Input.liftClosed]
  rcases List.mem_cons.mp j with rfl | j
  · exact c _ List.mem_cons_self
  exact c _ (.tail _ (.tail _ (.tail _ j)))

theorem actualTag : Pf (premises MP.laws) (tag 5) (2^222) := by
  have c (p) (hp : p ∈ facts) : p ∈ premises MP.laws := List.mem_append_left _ hp
  exact emitTag (x:=7) actualBase.facts
    (get (c _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      List.mem_cons_self)))))))))
    (get (c _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ List.mem_cons_self))))))))))))
    (get (c _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))))

theorem localHit {g : Fin 8 → Fin n} (e : Force.extend g (premises MP.laws) Γ)
    (L Z l D M : Fin n) :
    Strong.Pf Γ (bad badTag L Z (g 0) l D M (g 3) (g 4) (g 5) (g 6)) (2^222) := by
  have a := carry e actualTag
  rw [tagMap] at a
  rw [badTagEq]
  exact a.enlarge (by decide) le_rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
