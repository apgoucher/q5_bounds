import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchange
import Q5Bounds.Q5.Lower.Frontend.CodeRowExchangePoint

/-! # The complete ground input to the two addition inductions

A finite list of closed set formulas suffices. The ground derivations
are supplied at the same rank as the arithmetic rules. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Source (Deduction)
open AddSeed (Pf K)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {Ω Λ : List (HF.Formula 1)} {n : Nat} {Γ : List (HF.Formula n)}

def laws : List (HF.Formula 0) :=
  Values.sep (Interchange.point 1 0) ::
  Values.sep (LeftProof.addPoint 1 0) ::
  Values.sep (LeftProof.point 1 0) ::
  RawSeparate.sepF Iteration.P ::
  Values.sep (before 1 0) :: Values.sep (after 1 0) :: separation ::
  Values.sep (Values.pred symbols.add) :: Values.sep (Values.pred symbols.mul) ::
  NumberSetup.seed :: AddAdvance.premises

abbrev Small (u : HF.Formula 0) :=
  Deduction start (Line.read u Fin.elim0) K (2^224)

theorem separate {P : HF.Formula 2} (s : depth P ≤ 1000) : Small (Values.sep P) := by
  have a : depth (Values.test P (1 : Fin 5) 0) ≤ 1000 := by
    rw [Values.test,depth_rename]
    exact s
  exact (PathSeparate.sepAtSetup (n:=4) (Values.test P (1 : Fin 5) 0) (by decide) a).enlarge
    (by decide) (by decide)

theorem supply : Supply start Fin.elim0 laws K (2^224) := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  simp only [laws,AddAdvance.premises,List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rest
  · exact separate Interchange.small
  · exact separate LeftProof.addSmall
  · exact separate LeftProof.small
  · exact Iteration.separation.enlarge le_rfl (by decide)
  · exact separate (P:=before 1 0) (by decide +kernel)
  · exact separate (P:=after 1 0) (by decide +kernel)
  · have s : depth predicate ≤ 1000 := (hitDepth 0).le.trans (by decide)
    exact (PathSeparate.sepAtSetup (n:=4) predicate (by decide) s).enlarge (by decide) (by decide)
  · exact separate (P:=Values.pred symbols.add) ((Values.valueSize Values.addSize (1 : Fin 2) 0).trans (by decide))
  · exact separate (P:=Values.pred symbols.mul) ((Values.valueSize Values.mulSize (1 : Fin 2) 0).trans (by decide))
  · exact NumberSetup.seedSmall
  · exact AddAdvance.Cycle.asymmetry.enlarge (by decide) (by decide)
  · exact (Patch.update Patch.separation).enlarge le_rfl (by decide)
  exact (AddSeed.supply.facts _ rest).enlarge le_rfl (by decide)

structure Facts (Γ : List (HF.Formula n)) : Prop where
  data : Values.Data Γ
  order : Comparisons Γ
  comparison : LeftProof.Compare Γ
  product : LeftProof.Ind Γ
  addition : LeftProof.AddInd Γ
  exchange : Interchange.Ind Γ
  unpair : Order.closed n separation ∈ Γ

theorem facts : Facts laws := by
  have inc {p : HF.Formula 0} (h : p ∈ laws) : Order.closed 0 p ∈ laws := by
    rw [Order.closed,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext fun i => i.elim0,
      renameId]
    exact h
  have E : AddSeed.Env laws := by
    have a := AddSeed.env
    unfold laws AddAdvance.premises
    exact (((((((((((a.push _).push _).push _).push _).push _).push _).push _).push _).push _).push _).push _).push _
  exact ⟨⟨⟨E,
      inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))),
      inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))))⟩,
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))),
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))),
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))⟩,
    ⟨inc (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))),
      inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))⟩,
    inc (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))), inc (.tail _ (.tail _ (List.mem_cons_self))),
    inc (.tail _ (List.mem_cons_self)), inc (List.mem_cons_self),
    inc (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))⟩

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.Ground
end
