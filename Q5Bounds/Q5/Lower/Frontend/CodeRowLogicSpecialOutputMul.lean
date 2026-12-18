import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputPair

/-! # Multiplicative transport for a congruence address -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

theorem shiftProduct (A : Base Γ) (p : Pf Γ (prodF x y z) 0)
    (l : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e)
    (t : Pf Γ (.eq z w) j) :
    Pf Γ (prodF u v w) (max (max d e) j + 2^220) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v w) (max (max d e) j+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by omega),pad (Order.AtRank.symm (by decide) A.eq l) (by omega)⟩
    · exact ⟨pad r (by omega),pad (Order.AtRank.symm (by decide) A.eq r) (by omega)⟩
    exact ⟨pad t (by omega),pad (Order.AtRank.symm (by decide) A.eq t) (by omega)⟩
  have h := Order.AtRank.congr A.eq (prodF 0 1 2)
    (by rw [Unpair.prodDepth]; decide) _ _ a (by omega)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at h
  exact pad (ap h p) (by omega)

private theorem identify (A : Base Γ) (u : Pf Γ (prodF x y z) d)
    (v : Pf Γ (prodF x y w) 24) : Pf Γ (.eq z w) (d+300024) := by
  let P := prodF x y z
  let Q := prodF x y w
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have k := Unpair.LeftProof.sameMul (x:=x) (y:=y) (u:=z) (v:=w)
    (A.map a).facts.data (A.map a).facts.compare (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((t.inlineProof (extra P v)).inlineProof u) (by omega)

private def fresh {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

theorem Known.mul (a : Known Γ s f ρ α x d) (b : Known Γ s f ρ β y e)
    (p : Pf Γ (prodF x y z) 24) :
    Known Γ s f ρ (.bin .mul α β) z (max d e + 2^228) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g z)).imp .bot
  have bad : Pf (N :: Δ) .bot (max d e+2^220+300027+2^227) := by
    refine Calc.openMul (s:=u) (f:=v) (ρ:=τ) (a:=α) (b:=β) (z:=w) (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' y' pair L R sl sr
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have Y := b i (A.map ext) u.bind.bind (fresh x' (fresh (l w) (l ∘ v)))
      (wks (wks τ)) y' (fun r => ((keep r).push l (l w)).push id x') R sr
    have t' := carry i p
    rw [Line.rename_prod] at t'
    have E := identify (A.map ext) (shiftProduct (A.map ext) pair X Y (Order.AtRank.refl (by decide) (A.map ext).eq _)) t'
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact Strong.pad (ap no E) (by omega)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
