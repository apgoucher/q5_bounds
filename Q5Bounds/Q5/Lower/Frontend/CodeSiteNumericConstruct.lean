import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWrite

/-! # The two grammar introduction rules

Each constructor proves a semantic statement in the actual extended
context. The rules here introduce all guards and binders and write the
result at the address of the constructor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

theorem writeFormula (sg : depth good ≤ 1000) (B : Row.MP.Witness.Reach.Base Γ)
    (dom : Least.Domain Γ U A)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (nN : AddSeed.Pf Γ (number N) 0) (nz : AddSeed.Pf Γ (number z) 0)
    (nx : AddSeed.Pf Γ (number x) 0)
    (prove : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b σ y o, Pf Δ (.mem σ (f U)) 0 → Pf Δ (entryF 1 (f H) (f z) (f x) b) 0 →
      Pf Δ (number (f N)) 0 → Pf Δ (number (f z)) 0 → Pf Δ (numeralF (f z) 0) 0 →
      Pf Δ (number (f x)) 0 → Pf Δ (number b) 0 → Pf Δ (number y) 0 → Pf Δ (number o) 0 →
      Pf Δ (Assigned good (f T) σ (f N) (f z) y) 0 →
      Pf Δ (signed good (f U) (f D) (f x) b σ y o) FormulaWork) :
    Pf Γ (entryF 1 S N z x) (Work+30000) := by
  refine write sg B dom law le_rfl nN nz nx ?_ (fun h => by contradiction)
  intro _ m Δ f e i b σ y o live

  let L := [Assigned good (f T) σ (f N) (f z) y,number o,number y,number b,number (f x),
    numeralF (f z) 0,number (f z),number (f N),entryF 1 (f H) (f z) (f x) b,index 1 i (f N) (f z) (f x)]
  have j : Force.extend f Γ (L ++ Δ) := fun _ h => List.mem_append_right _ (e _ h)
  have t := prove j b σ y o (live.weaken (fun _ h => List.mem_append_right L h))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))
    (get (.tail _ (.tail _ (List.mem_cons_self))))
    (get (.tail _ (List.mem_cons_self)))
    (get (List.mem_cons_self))
  have h := (done t).imp.imp.imp.imp.imp.imp.imp.imp.imp.imp
  exact pad (h ((clauseSize sg ..).trans (by decide))) (by decide)

theorem writeTerm (sg : depth good ≤ 1000) (B : Row.MP.Witness.Reach.Base Γ)
    (dom : Least.Domain Γ U A)
    (law : Pf Γ (Strong.law (test good (term good)) A S (four H U T D)) 0)
    (nN : AddSeed.Pf Γ (number N) 0) (nw : AddSeed.Pf Γ (number w) 0)
    (nx : AddSeed.Pf Γ (number x) 0)
    (prove : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ σ a, Pf Δ (.mem σ (f U)) 0 →
      Pf Δ (number (f N)) 0 → Pf Δ (number (f w)) 0 → Pf Δ (number (f x)) 0 →
      Pf Δ (number a) 0 → Pf Δ (Assigned good (f T) σ (f N) (f w) a) 0 →
      Pf Δ (Least.someIn (f U) (output good (f H).succ (f U).succ (f T).succ
        (f D).succ σ.succ (f N).succ (f w).succ (f x).succ 0)) (2^238)) :
    Pf Γ (entryF 0 S N w x) (Work+30000) := by
  refine write sg B dom law (by decide) nN nw nx (fun h => by contradiction) ?_
  intro _ m Δ f e i σ a live

  let L := [Assigned good (f T) σ (f N) (f w) a,number a,number (f x),
    number (f w),number (f N),index 0 i (f N) (f w) (f x)]
  have j : Force.extend f Γ (L ++ Δ) := fun _ h => List.mem_append_right _ (e _ h)
  have t := prove j σ a (live.weaken (fun _ h => List.mem_append_right L h))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (List.mem_cons_self)))))
    (get (.tail _ (.tail _ (List.mem_cons_self))))
    (get (.tail _ (List.mem_cons_self)))
    (get (List.mem_cons_self))
  have h := (done t).imp.imp.imp.imp.imp.imp
  exact pad (h ((termClauseSize sg ..).trans (by decide))) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
