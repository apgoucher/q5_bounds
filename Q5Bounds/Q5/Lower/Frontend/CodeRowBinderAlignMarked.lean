import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftSpec
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBase

/-! # A marked graph cannot be the ordered pair representing a stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open private AddSeed.scope AddSeed.scopeEnv AddSeed.scopeMem AddSeed.witnesses
  AddSeed.openOrdered AddSeed.partsOf from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare
open AddSeed (Env Pf get pad extra ap raise)
variable {n : Nat} {Γ : List (HF.Formula n)} {z t w x y s b : Fin n}

private theorem clash (E : Env Γ) (zero : Pf Γ (empty z) 24)
    (eq : Pf Γ (.eq z s) 0) (h : Pf Γ (.mem x s) 80) :
    Pf Γ .bot 82 := by
  have a := ap (E.mem (E.refl x) (E.symm eq)) h
  exact ((zero.allE x).mp a).enlarge (of_decide_eq_true rfl) (by decide)

private theorem contradiction (E : Env Γ) (zero : Pf Γ (empty z) 24)
    (mem : Pf Γ (.mem z w) 24) (a : AddSeed.Parts Γ x y w s b) :
    Pf Γ .bot 106 := by
  have c₁ := clash (E.push (.eq z s)) (extra _ zero) (s:=s)
    (get List.mem_cons_self) (extra _ (E.rightMem a.singleton))
  have c₂ := clash (E.push (.eq z b)) (extra _ zero) (s:=b)
    (get List.mem_cons_self) (extra _ (E.rightMem a.both))
  exact AddSeed.orCases (AddSeed.doubletonOut a.outer mem) c₁ c₂
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem noOrdered (E : Env Γ) (m : Pf Γ (marked w) 0)
    (o : Pf Γ (ordered x y w) 24) : Pf Γ .bot 250 := by
  let P := andF (empty (0 : Fin (n+1))) (.mem 0 w.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  let Ξ := AddSeed.scope Δ x.succ y.succ w.succ
  have k := AddSeed.scopeEnv (E.next P) x.succ y.succ w.succ
  have a : AddSeed.Parts Ξ x.succ.succ.succ y.succ.succ.succ w.succ.succ.succ 1 0 :=
    AddSeed.partsOf List.mem_cons_self
  have u : Pf Ξ (andF (empty 2) (.mem 2 w.succ.succ.succ)) 0 :=
    get (AddSeed.scopeMem (Γ:=Δ) (p:=P) List.mem_cons_self x.succ y.succ w.succ)
  have t := contradiction k (u.left (of_decide_eq_true rfl))
    (u.right (of_decide_eq_true rfl)) a
  have v : Pf Δ (ordered x.succ y.succ w.succ) 24 := AddSeed.raise P o
  have r := AddSeed.openOrdered (p:=.bot) v t (of_decide_eq_true rfl) (by decide)
  exact m.exE (p:=P) (q:=.bot) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem impossible (E : Env Γ) (m : Pf Γ (marked w) 0) :
    Pf Γ ((Lookup.pair w).imp .bot) 348 := by
  let P := Lookup.pair w
  let q := ordered (1 : Fin (n+2)) 0 w.succ.succ
  let Δ := ex q :: (P :: Γ).map (rename Fin.succ)
  let Ξ := q :: Δ.map (rename Fin.succ)
  have u : Pf Ξ (marked w.succ.succ) 0 := AddSeed.raise q (AddSeed.raise (ex q) (extra P m))
  have r := noOrdered (((E.push P).next (ex q)).next q) u
    (x:=1) (y:=0) (get List.mem_cons_self)
  have h : Pf Δ (ex q) 0 := get List.mem_cons_self
  have v := h.exE (q:=.bot) r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have a : Pf (P :: Γ) P 0 := get List.mem_cons_self
  exact (a.exE (q:=.bot) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)).impI.enlarge
    (of_decide_eq_true rfl) (by decide)

theorem markedNotPair (E : Env Γ) (m : Strong.Pf Γ (marked w) 0) :
    Strong.Pf Γ ((Lookup.pair w).imp .bot) 348 := by
  have p := impossible (E.push (marked w)) (w:=w) (get List.mem_cons_self)
  exact (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof m

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
