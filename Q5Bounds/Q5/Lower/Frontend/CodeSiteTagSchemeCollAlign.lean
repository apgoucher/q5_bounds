import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScheme
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPair

/-! # Recover the two witnesses identified by the same filtered row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Strong (Pf pad get extra ap)
open SetArithmetic (three)
variable {n : Nat} {Γ : List (HF.Formula n)} {x y z r y' z' X a b : Fin n}

private theorem changeHead (E : AddSeed.Env Γ) (e : Pf Γ (.eq x y) 568)
    (h : Pf Γ (ordered x a b) 72) : Pf Γ (ordered y a b) 5000 := by
  have change : Order.AtRank.Agree Strong.K Γ (three x a b) (three y a b) 573 := by
    have self (t : Fin n) := pad (Order.AtRank.refl (k:=Strong.K) (by decide) E.toEqEnv t)
      (by decide : 2 ≤ 573)
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad e (by decide),Order.AtRank.symm (by decide) E.toEqEnv e⟩
    · exact ⟨self a,self a⟩
    · exact ⟨self b,self b⟩
  have move := Order.AtRank.congr E.toEqEnv (ordered (0 : Fin 3) 1 2)
    (by rw [DecoderLookup.orderedDepth]; decide) _ _ change (by decide)
  rw [Order.renameOrdered,Order.renameOrdered,DecoderLookup.orderedDepth] at move
  exact pad (ap move h) (by decide)

theorem align (E : AddSeed.Env Γ) (c : Pf Γ (ordered y z r) 24)
    (c' : Pf Γ (ordered y' z' r) 48)
    (j : Pf Γ (ordered y' X a) 72) (k : Pf Γ (ordered z' a b) 72) :
    Pf Γ (ordered y X a) 5000 ∧ Pf Γ (ordered z a b) 5000 := by
  let P := ordered y z r
  let Q := ordered y' z' r
  have parts := ((E.push P).push Q).graphComponents
    (x:=y') (y:=z') (u:=y) (v:=z) (w:=r)
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  have eq : Pf Γ (andF (.eq y' y) (.eq z' z)) 544 :=
    ((parts.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
      (extra P c')).inlineProof c
  exact ⟨changeHead E (eq.left (of_decide_eq_true rfl)) j,
    changeHead E (eq.right (of_decide_eq_true rfl)) k⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
