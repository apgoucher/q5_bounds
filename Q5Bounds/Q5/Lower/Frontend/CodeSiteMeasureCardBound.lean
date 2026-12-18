import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueExt
import Q5Bounds.Q5.Lower.Frontend.CodeForceBundle
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupport
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerLaw

/-! # The graph of a bijection from a predecessor of κ lies in P³(λ)

Transitivity puts both coordinates of each row in λ. The singleton
and doubleton therefore lie in the first power, their Kuratowski pair
in the second and the entire graph in the third. This deduction uses
only the range clause of the bijection hypothesis and equality laws. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (transitiveFormula)
open SetArithmetic (rename three)
open Measure (Pr specialize take ap pad)
open Measure.Seed.Support (Env doubletonOut orCases recordF equality)
open Superhuge (subset both)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v t a k l : Fin n}

def graphTests : List (HF.Formula 7) :=
  [transitiveFormula 2, transitiveFormula 1, .mem 1 2, .mem 0 1,
    Superhuge.bijective 3 0 1, rename (three 4 2 0) Power.claim,
    rename (three 5 4 0) Power.claim, rename (three 6 5 0) Power.claim] ++ equality

private def power (u v : Fin n) : HF.Formula n :=
  .all (both (.mem 0 v.succ) (subset 0 u.succ))

private theorem includeSub (h : Pr Γ (power u v) 0) (s : Pr Γ (subset x u) d) :
    Pr Γ (.mem x v) (d+30) := by
  have hit : Pr Γ (both (.mem x v) (subset x u)) 2 :=
    specialize h x (of_decide_eq_true rfl)
  exact pad (ap (hit.right (of_decide_eq_true rfl)) s) (by omega)

private theorem intoLeft (h : Env Γ) (m : Pr Γ (.mem x u) d) :
    Pr (.eq z x :: Γ) (.mem z u) (d+20) := by
  have E := h.push (.eq z x)
  have eq : Pr (.eq z x :: Γ) (.eq z x) 0 := take List.mem_cons_self
  exact pad (ap (Env.mem E (Env.symm E eq) (Env.refl E u)) (Order.AtRank.extra _ m)) (by omega)

private theorem inPower (h : Env Γ) (l : Pr Γ (power u v) 0)
    (a : Pr Γ (.mem x u) d) (b : Pr Γ (.mem y u) d)
    (t : Pr Γ (doubleton x y z) 48) : Pr Γ (.mem z v) (d+160) := by
  let p := HF.Formula.mem 0 z.succ
  let Δ := p :: Γ.map (rename Fin.succ)
  have E : Env Δ := h.next p
  have a' : Pr Δ (.mem x.succ u.succ) d := Order.AtRank.extra p (a.subst Fin.succ)
  have b' : Pr Δ (.mem y.succ u.succ) d := Order.AtRank.extra p (b.subst Fin.succ)
  have t' : Pr Δ (doubleton x.succ y.succ z.succ) 48 := Order.AtRank.extra p (t.subst Fin.succ)
  have cs := doubletonOut t' (w:=0) (take (d:=0) List.mem_cons_self)
  have item := orCases cs (intoLeft E a') (intoLeft E b')
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have sub : Pr Γ (subset z u) (d+130) :=
    item.impI.allI.enlarge (of_decide_eq_true rfl) (by omega)
  exact includeSub l sub

private theorem pairIn (h : Env Γ) (l : Pr Γ (power u v) 0) (m : Pr Γ (power v t) 0)
    (a : Pr Γ (.mem x u) 100) (b : Pr Γ (.mem y u) 100)
    (row : Pr Γ (VonNeumannArithmetic.ordered x y z) 48) : Pr Γ (.mem z t) 516 := by
  let body : HF.Formula (n+2) := andF (doubleton x.succ.succ x.succ.succ 1)
    (andF (doubleton x.succ.succ y.succ.succ 0) (doubleton 1 0 z.succ.succ))
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} {d : Nat} (p : Pr Γ P d) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) d :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (power u.succ.succ v.succ.succ) 0 := lift l
  have hi : Pr Θ (power v.succ.succ t.succ.succ) 0 := lift m
  have ax : Pr Θ (.mem x.succ.succ u.succ.succ) 100 := lift a
  have by' : Pr Θ (.mem y.succ.succ u.succ.succ) 100 := lift b
  have raw : Pr Θ body 0 := take List.mem_cons_self
  unfold body at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have i := inPower E lo ax ax (pad (raw.left (of_decide_eq_true rfl)) (by decide))
  have j := inPower E lo ax by' (rest.left (of_decide_eq_true rfl))
  have result := inPower E hi i j (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ t.succ) 468 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  change Pr Γ (ex (ex body)) 48 at row
  exact row.exE (q:=.mem z t) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem below (h : Pr Γ (transitiveFormula u) 0)
    (a : Pr Γ (.mem y u) 0) (b : Pr Γ (.mem x y) d) : Pr Γ (.mem x u) (d+10) := by
  have l := specialize h y (of_decide_eq_true rfl)
  have r := specialize (ap l a) x (of_decide_eq_true rfl)
  exact pad (ap r b) (by omega)

private theorem rowIn (h : Env Γ) (l₁ : Pr Γ (power l u) 0) (l₂ : Pr Γ (power u v) 0)
    (trL : Pr Γ (transitiveFormula l) 0) (trK : Pr Γ (transitiveFormula k) 0)
    (kl : Pr Γ (.mem k l) 0) (ak : Pr Γ (.mem a k) 0)
    (row : Pr Γ (ex (ex (recordF z a k))) 80) : Pr Γ (.mem z v) 612 := by
  let body := recordF z a k
  let Δ := ex body :: Γ.map (rename Fin.succ)
  let Θ := body :: Δ.map (rename Fin.succ)
  have E : Env Θ := (h.next (ex body)).next body
  have lift {P : HF.Formula n} (p : Pr Γ P 0) :
      Pr Θ (rename Fin.succ (rename Fin.succ P)) 0 :=
    Order.AtRank.extra body ((Order.AtRank.extra (ex body) (p.subst Fin.succ)).subst Fin.succ)
  have lo : Pr Θ (power l.succ.succ u.succ.succ) 0 := lift l₁
  have hi : Pr Θ (power u.succ.succ v.succ.succ) 0 := lift l₂
  have low : Pr Θ (transitiveFormula k.succ.succ) 0 := lift trK
  have high : Pr Θ (transitiveFormula l.succ.succ) 0 := lift trL
  have ka : Pr Θ (.mem a.succ.succ k.succ.succ) 0 := lift ak
  have lk : Pr Θ (.mem k.succ.succ l.succ.succ) 0 := lift kl
  have raw : Pr Θ (recordF z a k) 0 := take List.mem_cons_self
  unfold recordF at raw
  have rest := raw.right (of_decide_eq_true rfl)
  have xk := below low ka (raw.left (of_decide_eq_true rfl))
  have xl := below high lk xk
  have yl := below high lk (rest.left (of_decide_eq_true rfl))
  have result := pairIn E lo hi (pad xl (by decide)) (pad yl (by decide))
    (rest.right (of_decide_eq_true rfl))
  have raw' : Pr Δ (ex body) 0 := take List.mem_cons_self
  have out : Pr Δ (.mem z.succ v.succ) 564 :=
    raw'.exE result (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact row.exE (q:=.mem z v) out (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem graphBound : Pr graphTests (.mem 3 6) 4000 := by
  have E : Env graphTests :=
    ⟨List.mem_append_right _ List.mem_cons_self,
     List.mem_append_right _ (.tail _ List.mem_cons_self),
     List.mem_append_right _ (.tail _ (.tail _ List.mem_cons_self)),
     List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩
  have trL : Pr graphTests (transitiveFormula 2) 0 := take List.mem_cons_self
  have trK : Pr graphTests (transitiveFormula 1) 0 := take (.tail _ List.mem_cons_self)
  have kl : Pr graphTests (.mem 1 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have ak : Pr graphTests (.mem 0 1) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have law : Pr graphTests (Superhuge.bijective 3 0 1) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have p₁ : Pr graphTests (power 2 4) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have p₂ : Pr graphTests (power 4 5) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have p₃ : Pr graphTests (power 5 6) 0 :=
    take (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
  unfold Superhuge.bijective at law
  have fn := law.left (by decide +kernel)
  unfold Superhuge.mapOn at fn
  have rows : Pr graphTests (.all (.imp (.mem 0 4) (ex (ex (recordF 0 1 2))))) 72 :=
    (fn.right (by decide +kernel)).right (by decide +kernel)
  let hit := HF.Formula.mem (0 : Fin 8) 4
  let Δ := hit :: graphTests.map (rename Fin.succ)
  have lift {P : HF.Formula 7} (h : Pr graphTests P 0) : Pr Δ (rename Fin.succ P) 0 :=
    Order.AtRank.extra hit (h.subst Fin.succ)
  have recd : Pr Δ (ex (ex (recordF 0 1 2))) 80 := by
    have atRow := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra hit atRow) (take (d:=0) List.mem_cons_self)) (by decide)
  have part : Pr Δ (.mem 0 6) 612 := rowIn (l:=3) (u:=5) (a:=1) (k:=2) (E.next hit)
    (lift p₁) (lift p₂) (lift trL) (lift trK) (lift kl) (lift ak) recd
  have sub : Pr graphTests (subset 3 5) 618 := part.impI.allI.enlarge (by decide) le_rfl
  exact pad (includeSub p₃ sub) (by decide)

/-! ## Forcing the graph bound at the same seven names -/
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open Q5Bounds.Frontend.SetProof.Order (closed)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {h : Nat} {w : Site n} {ρ : Fin 7 → Fin n} {p : Fin n}

attribute [local irreducible] Force.tr

private theorem literalLaw {q : HF.Formula 0} (a : Pf Γ (tr w p Fin.elim0 q) h) :
    Pf Γ (tr w p ρ (closed 7 q)) h := by
  rw [closed,Force.trRename,show ρ ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n)
    from funext (fun i => i.elim0)]
  exact a

private theorem room : ∀ q ∈ graphTests, depth q ≤ 2^220 := by
  simp only [graphTests,equality,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem boundAt (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T) (names : ∀ j, Pf Γ (Force.named w (ρ j)) T)
    (large : Pf Γ (tr w p ρ (transitiveFormula 2)) (310*T))
    (small : Pf Γ (tr w p ρ (transitiveFormula 1)) (310*T))
    (kl : Pf Γ (tr w p ρ (.mem 1 2)) (310*T))
    (ak : Pf Γ (tr w p ρ (.mem 0 1)) (310*T))
    (bij : Pf Γ (tr w p ρ (Superhuge.bijective 3 0 1)) (310*T))
    (p₁ : Pf Γ (tr w p ρ (rename (three 4 2 0) Power.claim)) (310*T))
    (p₂ : Pf Γ (tr w p ρ (rename (three 5 4 0) Power.claim)) (310*T))
    (p₃ : Pf Γ (tr w p ρ (rename (three 6 5 0) Power.claim)) (310*T)) :
    Pf Γ (tr w p ρ (.mem 3 6)) (311*T) := by
  have eq : ForcedUnique.Equalities Γ w p (310*T) := ForcedUnique.equalities A C v (by decide)
  have b : Bundle.Ready Γ w p ρ graphTests (310*T) := by
    refine ⟨⟨fun q m => ?_⟩,v,names⟩
    simp only [graphTests,equality,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact large
    · exact small
    · exact kl
    · exact ak
    · exact bij
    · exact p₁
    · exact p₂
    · exact p₃
    · exact literalLaw eq.refl
    · exact literalLaw eq.symm
    · exact literalLaw eq.trans
    · exact literalLaw eq.mem
  exact Force.pad (b.force graphBound le_rfl room A.order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
