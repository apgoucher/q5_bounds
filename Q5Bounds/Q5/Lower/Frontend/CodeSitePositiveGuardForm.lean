import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumber

/-! # Using the region's actual omega for the translated number test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open Q5Bounds.Choice.Relativize (rel)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

private theorem viaSet {p q : HF.Formula (n+1)}
    (m : Pf Γ (ex (andF (.mem 0 U.succ) p)) 192)
    (g : Pf Γ (inside U (q.imp (.mem w.succ 0))) 0)
    (h : depth p ≤ 500) (l : depth q ≤ 500)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (q.imp (.mem w.succ 0)) 26 → Pf Δ p 0 → Pf Δ (number w.succ) 1100) :
    Pf Γ (number w) 1800 := by
  let R := andF (.mem 0 U.succ) p
  let Δ := R :: Γ.map (rename Fin.succ)
  have r : price R ≤ Strong.K := fit (by simp only [R,depth_and,depth];omega)
  have a : Pf Δ R 0 := get List.mem_cons_self
  have e := Force.comp (Strong.bind Γ R) (Force.addContext Δ p)
  have f : Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 U.succ).imp (q.imp (.mem w.succ 0))) 2 :=
    g.fresh.enlarge (max_le le_rfl (fit (by simp only [depth]; omega))) le_rfl
  have j := ap (extra R f) (a.left r)
  have b := go e (extra p (pad j (by decide))) (get List.mem_cons_self)
  have y : Pf Δ (rename Fin.succ (number w)) 1124 := by
    rw [Line.rename_number]
    exact b.inlineProof (a.right r)
  exact pad (m.exE (q:=number w) y (Strong.room (by simp only [depth_ex,depth_and,depth];omega))
    (Strong.room (by rw [DecoderLookup.numberDepth];decide))) (by decide)

theorem numberFromInside (G : Ground Γ U)
    (guarded : Pf Γ (inside U ((inductIn U.succ 0).imp (.mem w.succ 0))) 0) :
    Pf Γ (number w) 1800 := by
  refine viaSet (omegaExists G) guarded (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ j h b
  have sz : price (andF (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin (n+1)))
      (entryDomain 0)) ≤ Strong.K := of_decide_eq_true rfl
  exact omegaUse (w:=w.succ) (ω:=0) (G.map j) h (b.left sz) (b.right sz)

open private LaverWA0.VonNeumannArithmetic.neg LaverWA0.VonNeumannArithmetic.iffF
  from Q5Bounds.Theory.VonNeumannArithmetic

private theorem guardForm (U w : Fin n) :
    rel (number (0 : Fin 1)) U (fun _ => w) =
      inside U ((inductIn U.succ 0).imp (.mem w.succ 0)) := by
  simp only [LaverWA0.VonNeumannArithmetic.number,LaverWA0.VonNeumannArithmetic.inductiveSet,empty,successor,andF,
    LaverWA0.VonNeumannArithmetic.iffF,LaverWA0.VonNeumannArithmetic.neg,ex,orF,
    Superhuge.both,inductIn,firstIn,stepIn,inside,someIn,rel,Fin.cases_zero,Fin.cases_succ,
    Function.comp_apply]
  rfl

theorem numberOfGuard (G : Ground Γ U)
    (read : Pf Γ (rel (number (0 : Fin 1)) U (fun _ => w)) 0) :
    Pf Γ (number w) 1800 := by
  rw [guardForm] at read
  exact numberFromInside G read
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
