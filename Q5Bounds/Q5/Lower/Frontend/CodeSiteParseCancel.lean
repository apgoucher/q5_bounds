import Q5Bounds.Q5.Lower.Frontend.CodeSiteParseUnique

/-! # Closing the singleton path cancellation law at the parser's arity -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get ap pad extra fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure (divMap)
open private DecoderArithmetic.Path.multipleMap DecoderArithmetic.Path.boundMap
  DecoderArithmetic.Path.outputMap DecoderArithmetic.Path.cancelSize
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

private def Request (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) :=
  Base Γ → depth p ≤ 4000 → Pf Γ p d

private theorem Request.all {r : HF.Formula (n+1)}
    (h : Request (Γ.map (rename Fin.succ)) r d) : Request Γ (.all r) (d+4) := by
  intro A sm
  have e : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ i => List.mem_map_of_mem i
  exact (h (A.map e) (by rw [depth] at sm;omega)).allI.enlarge (max_le le_rfl (fit sm)) le_rfl

private theorem Request.imp (h : Request (p::Γ) q d) : Request Γ (.imp p q) (d+2) := by
  intro A sm
  exact (h (A.map (Force.addContext Γ p)) (by rw [depth] at sm;omega)).impI.enlarge
    (max_le le_rfl (fit sm)) le_rfl

private theorem abstractCancel : Request Γ (Order.closed n DecoderArithmetic.Path.cancel)
    (2^235+40) := by
  simp only [Order.closed,DecoderArithmetic.Path.cancel,DecoderArithmetic.Path.cancelAt,
    DecoderArithmetic.Path.unique,rename,Line.rename_number,divMap,
    DecoderArithmetic.Path.multipleMap,DecoderArithmetic.Path.boundMap,
    DecoderArithmetic.Path.outputMap]
  refine Request.all (Request.all (Request.all (Request.all ?_)))
  refine Request.imp (Request.imp (Request.imp (Request.imp ?_)))
  refine Request.imp (Request.imp (Request.imp ?_))
  refine Request.all (Request.imp (Request.imp (Request.imp ?_)))
  simp only [List.map_cons,Line.rename_number,DecoderArithmetic.Path.multipleMap,
    DecoderArithmetic.Path.boundMap,DecoderArithmetic.Path.outputMap]
  intro A _
  exact uniqueMark (r:=4) (l:=3) (M:=2) (w:=1) (a:=0) A
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)

theorem cancel (A : Base Γ) : Pf Γ (Order.closed n DecoderArithmetic.Path.cancel) (2^236) := by
  refine pad (abstractCancel A ?_) (by decide)
  have h := DecoderArithmetic.Path.cancelSize
  rw [Order.closed,depth_rename,DecoderArithmetic.Path.cancel,depth,depth,depth,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
