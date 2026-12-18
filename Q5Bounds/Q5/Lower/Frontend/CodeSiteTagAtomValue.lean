import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomDiagram

/-! # Decoder variables have one value at the current stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Row Row.Rejection Row.Rejection.Probe.Logic Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open Propositional (law)
open Term (tripleMap)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i j k l a x y u v σ : Fin n} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)}

theorem singleValue (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number i) 512) (code : Pf Γ (tagged 0 i k) 64)
    (given : Pf Γ (tripleF (s 4) i σ x) (2^234)) (other : Pf Γ (tripleF (s 4) i σ u) 48) :
    Pf Γ (.eq u x) (2^234+16) := by
  let P := tagged 0 i k
  let Q := tripleF (s 4) i σ x
  let T := tripleF (s 4) i σ u
  have e := Force.comp (Force.comp (Force.addContext Γ P) (Force.addContext _ Q))
    (Force.addContext _ T)
  have h := Term.variableUnique (a:=i) (σ:=σ) (x:=x) (y:=u) (i:=0) (r:=k)
    (B.basis.map e) (B.ground.map e)
    (pad (extra T (extra Q (extra P B.terms))) (by decide))
    (pad (extra T (extra Q (extra P live))) (by decide))
    (extra T (extra Q (extra P num))) (get (.tail _ (.tail _ List.mem_cons_self))) (by decide)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have a := ap (Recognize.close (p:=T) (of_decide_eq_true rfl) (of_decide_eq_true rfl) h)
    (extra Q (extra P other))
  have b := ap (Recognize.close (p:=Q) (of_decide_eq_true rfl) (of_decide_eq_true rfl) a)
    (extra P given)
  exact pad (ap (Recognize.close (p:=P) ((MP.Tag.tagSize (by decide) i k).trans (by decide))
    (of_decide_eq_true rfl) b) code) (by decide)

theorem transportRelation (E : Order.EqEnv Γ)
    (l : Pf Γ (.eq u x) (2^234+16)) (r : Pf Γ (.eq v y) (2^234+16))
    (z : Pf Γ (rel op u v) 48) : Pf Γ (rel op x y) (2^234+128) := by
  have a : Order.AtRank.Agree Strong.K Γ (two u v) (two x y) (2^234+21) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) E l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) E r⟩
  have q := Order.AtRank.congr E (rel op 0 1)
    (by rw [relSize]; decide) _ _ a (by decide)
  rw [relMap,relMap,relSize] at q
  exact pad (ap q z) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
