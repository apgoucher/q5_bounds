import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderChecks
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderFields

/-! # A failed universal tag gives a unary rejection

In the direct branch, generalisation implies that the outermost
constructor is universal. Refuting that single comparison suffices
regardless of the two context lengths or the inner constructor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval.RejectPath (badUnary)
open GraphKit (depth depth_and)
open Strong (Pf ap extra get)
open Trail (Fits Stage)

variable {n d : Nat} {Γ : List (HF.Formula n)}

theorem unaryShape : badUnary = eight checks := rfl

private theorem refute {a b u p q : HF.Formula n}
    (tag : Fits Γ a d) (bad : Fits Γ (b.imp .bot) d) :
    Fits Γ ((andF p (andF (a.imp (andF b u)) q)).imp .bot) (max 48 d+28) := by
  intro s
  let t := a.imp (andF b u)
  let w := andF t q
  let z := andF p w
  have size : price z ≤ Strong.K ∧ price w ≤ Strong.K ∧ price (andF b u) ≤ Strong.K ∧
      price (z.imp .bot) ≤ Strong.K ∧ depth a ≤ 2^245 ∧ depth (b.imp .bot) ≤ 2^245 := by
    simp only [price,Strong.K,z,w,t,depth,depth_and] at s ⊢
    omega
  obtain ⟨hz,hw,hu,hb,ht,hf⟩ := size
  have h : Pf (z :: Γ) z 0 := get List.mem_cons_self
  have g := (h.right hz).left hw
  have c := (ap g (extra z (tag ht))).left hu
  have k := ap (extra z (bad hf)) c
  exact k.impI.enlarge (max_le le_rfl hb) (by omega)

theorem compare {f : Fin 18 → Fin n}
    (a : Fits Γ (stage.view f header) (2^237))
    (b : Fits Γ (stage.view f premise) (2^237))
    (t : Fits Γ (stage.view f (Trail.Loaded.tag 29)) (2^237))
    (r : Fits Γ ((stage.view f (.eq (.var 10) (.lit 9))).imp .bot) (2^237)) :
    Fits Γ (stage.view f checks) (2^238) := by
  have no : Fits Γ (stage.view f (.neg required)) (max 48 (2^237)+28) :=
    refute (p:=stage.view f (.eq (.var 13) (.bin .add (.var 9) (.lit 1))))
      (u:=stage.view f (.eq (.var 11) (.var 14)))
      (q:=stage.view f (.imp (Trail.Loaded.tag 30) (.eq (.var 10) (.var 14)))) t r
  have branch := Stage.both b (Stage.both (Stage.left (Trail.Loaded.tag 30) t) no)
  exact (Stage.both a (Stage.left substitution branch)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
