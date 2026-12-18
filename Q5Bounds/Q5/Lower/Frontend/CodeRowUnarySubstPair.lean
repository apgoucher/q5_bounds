import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstScan

/-! # Codes of the two nested pairs used by the auxiliary scan

The outer tag is 1 for a vector cell and 2 for an application.
The body obtains the very inner pair equation used by the scanner.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open Strong (Pf pad get extra ap carry)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open MatrixEval (P E)
open MatrixEval.Table (row)
open Trail (Fits Stage)
open Calc (Tree avoids)
open Logic.Special.Counter (Coordinate Output Issue contextAt remainingPrice chooseLabel)
open Row.Unary.Subst.Finite (field fieldMap fieldBound Compressed)
open Recognize (site)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m u d j : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {ρ : Fin 17 → Fin n}
  {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
  {N V L R z a b v l M h : Fin n} {α β γ : E} {p : P}

open MatrixEval.Coding (pair)
open Source.Forcing.Arithmetic.Test (tagged pairF)
variable {x y : Fin n}

theorem Book.withCode (q : Book Γ t f ρ N V L R)
    (tag : j ≤ 2) (l : Tree Γ t.slots f t.reg α a 1)
    (r : Tree Γ t.slots f t.reg β b 1)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ c h, Pf Δ (number c) 512 → Pf Δ (number h) 512 →
      Pf Δ (tagged j c h) 0 → Pf Δ (pairF (g a) (g b) h) 0 →
      Tree Δ t.slots (g ∘ f) t.reg (pair (.lit j) (pair α β)) c 3 →
      Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+14000) := by
  intro size
  let neg := (t.view f p).imp .bot
  let i := Force.addContext Γ neg
  have no : Pf (neg::Γ) .bot (d+13900) := by
    refine pad (Logic.Special.Counter.join (d:=d+10100) (q.base.map i)
      (l.map i).numeric (r.map i).numeric ?_) (by omega)
    intro Θ e nh pr
    let w := Force.comp i e
    let arg : Tree Θ t.slots (Fin.succ ∘ f) t.reg (pair α β) 0 2 :=
      .node (AddSeed.pad nh (by decide)) (AddSeed.pad pr (by decide)) (l.map w) (r.map w)
    refine pad (atVariableTag (t:=t) (d:=d+10) (Q:=.bot) (q.base.map w) tag arg
      (of_decide_eq_true rfl) ?_) (by omega)
    intro u Δ g e' c nc label tr
    have m := Force.comp e e'
    have t₀ := carry m (get (Γ:=neg::Γ) (p:=neg) (d:=0) List.mem_cons_self)
    unfold neg Stage.view at t₀
    rw [rename,rename,Line.rename_comp] at t₀
    have pr' : Pf Θ (pairF a.succ b.succ 0) 0 := pr.enlarge (by decide) le_rfl
    have pr'' := MP.Tag.mapPair e' pr'
    have step := Force.comp i m
    have v := body (g:=g ∘ Fin.succ) step c (g 0) (nc.enlarge (by decide) (by decide))
      (MP.numMap e' (nh.enlarge (by decide) (by decide))) label
      pr'' tr
    exact pad (ap t₀ (v (by rw [Stage.view,depth_rename] at size ⊢;exact size))) (by omega)
  apply no.impI.classical.enlarge _ (by omega)
  simp only [price,Strong.K,neg,depth]
  omega

theorem Book.withNext (q : Book Γ t f ρ N V L R)
    (arg : Tree Γ t.slots f t.reg (.var 18) x 1)
    (body : ∀ {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u},
      Force.extend g Γ Δ → ∀ i, Pf Δ (successor (g x) i) 0 →
      Tree Δ t.slots (g ∘ f) t.reg succExpr i 3 → Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f p) (d+40000) := by
  intro size
  refine atNextIndex (t:=t) q.base arg size ?_
  intro u Δ g e i hi tr
  rw [Stage.view,Line.rename_comp]
  exact body e i hi (tr.raise (by decide)) (by rw [Stage.view,depth_rename] at size ⊢; exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
