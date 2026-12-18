import Q5Bounds.Q5.Lower.Frontend.CodeRowMPStrict
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPContext
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotone

/-! # Cancelling the final common summand in a pair shell

For i < j choose successor slots a for i and b for x+i. The successor
equation gives x+a=b. Since a ≤ j, monotonicity yields b ≤ x+j, hence
x+i < x+j. Trichotomy then rules out distinct right summands at the
same output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed
open SetArithmetic (rename)
open Unpair (plusMap before plusNumber splitAt)
open private Input.compare from Q5Bounds.Q5.Lower.Frontend.CodeRowInputOrder
variable {n d : Nat} {Γ : List (HF.Formula n)} {x i j u v : Fin n}

/-- The arithmetic of the pair code is shared by row parsing and
address cancellation. Both use only the numerical facts and laws. -/
structure Numeric (Γ : List (HF.Formula n)) : Prop where
  facts : Commutative.Facts Γ
  laws : ∀ p ∈ MP.laws, Order.closed n p ∈ Γ

theorem Numeric.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (A : Numeric Γ) (i : Force.extend f Γ Δ) : Numeric Δ :=
  ⟨A.facts.map i, fun p h => Values.closedMap i (A.laws p h)⟩

namespace Sum

theorem comparisons (A : Numeric Γ) : Unpair.Comparisons Γ :=
  ⟨A.laws _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ List.mem_cons_self))))))))))))))))))))))))))))))))))))), A.laws _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))⟩

theorem trichotomy (A : Numeric Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) : Pf Γ (Recognize.compareAt i j) 3768 :=
  Input.compare A.facts.data (comparisons A) (A.laws _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))) ni nj

theorem strict (A : Numeric Γ) (lt : Pf Γ (.mem i j) 24)
    (l : Pf Γ (plus x i u) 48) (r : Pf Γ (plus x j v) 48) :
    Pf Γ (.mem u v) 600000 := by
  have F := A.facts
  refine pad (Values.pickSucc (p:=.mem u v) (e:=590000) F.data
    (Difference.guards l).2 (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f t a _ si
  refine pad (Values.pickSucc (p:=.mem (f u) (f v)) (e:=580000) (F.data.map t)
    (pad (plusNumber (plusMap t l)) (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h b nb su
  let k := Force.comp t h
  have B := A.map k
  have L := plusMap k l
  have R := plusMap k r
  have s := Values.succMap h si
  have q := Unpair.successorBelow B.facts.data (comparisons B) s
    (Difference.guards R).2 (Values.carry k lt)
  have a₀ := Unpair.advanceSum B.facts.data (pad L (by decide)) s su
  let p := plus (g (f x)) (g a) b
  let w := before (g a) (g (f j))
  have T := B.map (Force.comp (Force.addContext Δ' p) (Force.addContext (p :: Δ') w))
  have bound : Pf (w :: p :: Δ') (before b (g (f v))) (2^19) :=
    DecoderArithmetic.Monotone.add (x:=g (f x)) (j:=g a) T.facts (T.laws _ (.tail _ List.mem_cons_self))
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self)) (extra _ (extra _ R))
  have limit := (bound.inlineProof (extra p q)).inlineProof a₀
  have e := AddAdvance.selfMember B.facts.data.basis.env (pad su (by decide))
  exact pad (Strict.strictWeak B.facts (pad nb (by decide)) (pad (plusNumber R) (by decide))
    e limit) (by decide)

private theorem blocked (A : Numeric Γ) (lt : Pf Γ (.mem i j) 24)
    (l : Pf Γ (plus x i u) 48) (r : Pf Γ (plus x j u) 48) :
    Pf Γ .bot 600002 := by
  have a : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  have q := strict A lt l r
  exact ((((a.allE u).allE u).mp q).mp q).enlarge (of_decide_eq_true rfl) (by decide)

theorem cancel (A : Numeric Γ) (l : Pf Γ (plus x i u) 48) (r : Pf Γ (plus x j u) 48) :
    Pf Γ (.eq i j) 601000 := by
  have t := trichotomy A (Difference.guards l).2 (Difference.guards r).2
  let p := HF.Formula.mem i j
  let q := HF.Formula.mem j i
  let e := HF.Formula.eq i j
  have a : Pf (p :: Γ) e 600012 := by
    have z := blocked (i:=i) (j:=j) (A.map (Force.addContext Γ p))
      (get List.mem_cons_self) (extra p l) (extra p r)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have w : Pf (q :: Γ) e 600012 := by
    have z := blocked (i:=j) (j:=i) (A.map (Force.addContext Γ q))
      (get List.mem_cons_self) (extra q r) (extra q l)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  let H := orF e q
  have step : Pf (H :: Γ) e 600100 := by
    have he : Pf (e :: H :: Γ) e 0 := get List.mem_cons_self
    have hq : Pf (q :: H :: Γ) e 600012 :=
      w.weaken (fun _ h => (List.mem_cons.mp h).elim (fun t => List.mem_cons.mpr (Or.inl t))
        (fun t => .tail _ (.tail _ t)))
    exact pad (splitAt (get (p:=H) (d:=0) List.mem_cons_self) he hq (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt t a step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Sum
end Q5Bounds.Frontend.SetProof.Row.MP.Tag
end
