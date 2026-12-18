import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff

/-! # Supply a uniform stage at the actual forcing site

The three facts inserted into the local context are the parent's level
membership, its liveness, and the upper bound θ < b. All are discharged
here. The conclusion retains no hypothesis on local order tables or
the regularity of intermediate ranks.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}
variable {θ J : Fin n}

open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open Order.Compose (trans ordOfReg)

theorem withStage (e : Force.extend α (expanded (target (site Ω))) Γ)
    (a : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) x (57+2^120))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ J, Stage Δ (f ∘ α) (f x) θ J → Pf Δ .bot d) :
    Pf Γ .bot (d+2^242) := by
  have L := projectionLaw e
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have t := (setupLaws Λ).map (comp (Select.headExtension (setupTheory Λ)) e)
  let P := HF.Formula.mem x (α 12)
  let Q := named (targetSite α) x
  refine pad (withOrder (d:=d+2^130) e a.data.low.ground.equality ?_) (by omega)
  intro Δ i lim O
  let Θ := Q :: P :: Δ
  have k : Force.extend id Δ Θ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have j : Force.extend id Γ Θ := comp i k
  have b : Pf Θ .bot (78+d+2^110) := by
    refine chooseRegular (x:=x) (d:=78+d) (a.data.low.map j) (Order.extra Q (Order.extra P lim))
      (get (.tail _ List.mem_cons_self)) ?_
    intro m Ξ f g θ J F h sm
    have w : Force.extend f Γ Ξ := comp j g
    have hi := trans (ordOfReg (a.data.high.map w).reg) (carry w a.data.rise) h
    let R := HF.Formula.mem θ (f (α 11))
    have z := Force.addContext Ξ R
    have r : Force.extend f Γ (R :: Ξ) := comp (f:=f) (g:=id) w z
    have p : Pf Θ (named (targetSite α) x) 512 := get List.mem_cons_self
    have v := t.map r
    have stage : Stage (R :: Ξ) (f ∘ α) (f x) θ J :=
      ⟨F.map z,Order.extra R h,get List.mem_cons_self,Order.extra R sm,
        Order.extra R (carry g p),((O.map k).map g).map z,v.pair,
        DecoderArithmetic.Values.closedMap r L,NumberCases.obtainZero v.nums.seed⟩
    exact (body r θ J stage).inlineProof hi
  have live : Pf Δ Q (57+2^120) := carry i l.live
  have low : Pf Δ P (57+2^120) := carry i l.low
  exact pad ((b.inlineProof (Order.extra P live)).inlineProof low) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
