import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSquare

/-! # Distinct square intervals are disjoint

For two rows with the same output, suppose k<l. Introduce a=k+1 and
b=q+a. The first row forces its output to be less than b, which equals
a². From a≤l obtain b≤l², and from the second row obtain l²≤z.
This contradicts irreflexivity at z. The argument works in either order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open Unpair (plusMap prodMap before plusNumber splitAt)
open Values (num carry succMap)
open GraphKit (depth depth_and depth_ex)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s : Fin n}

theorem crossing (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s z i j)
    (lt : Pf Γ (.mem k l) 24) (su : Pf Γ (successor k a) 24) (na : Pf Γ (number a) 24)
    (t : Pf Γ (plus q a b) 48) (nb : Pf Γ (number b) 24) : Pf Γ .bot (2^223+2^219) := by
  have g := L.upper A su t
  have m := L.next A su t
  have le := Unpair.successorBelow A.facts.data (Sum.comparisons A) su R.index lt
  let P := prodF a a b
  let Q := before a l
  have B := A.map (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
  have e := squares (a:=a) (b:=l) (p:=b) (q:=r) B (extra _ (extra _ (pad na (by decide))))
    (extra _ (extra _ R.index)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ R.square))
  have w := (e.inlineProof (extra P le)).inlineProof m
  have v := Strict.strictWeak A.facts (pad nb (by decide)) (Commutative.mulNumber R.square) g w
  have u := Strict.strictWeak A.facts (Commutative.mulNumber R.square) R.value v (R.lower A)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE z).allE z).mp u).mp u).enlarge (of_decide_eq_true rfl) (by decide)

theorem disjoint (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s z i j)
    (lt : Pf Γ (.mem k l) 24) : Pf Γ .bot (2^223+2^220) := by
  refine pad (Values.pickSucc (p:=.bot) (e:=2^223+2^219+100) A.facts.data L.index
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h a na su
  have nq : Pf Γ (number q) 512 := pad (plusNumber L.middle) (by decide)
  refine pad (Values.pick (p:=.bot) (e:=2^223+2^219) Values.addSize
    ((A.facts.data.map h).sum (num h nq) (pad na (by decide))) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' b nb t
  have J := Force.comp h h'
  have su' := succMap h' su
  have na' := num h' na
  have t' : Pf Δ' (plus (g (f q)) (g a) b) 48 := pad t (by decide)
  exact crossing (a:=g a) (b:=b) (A.map J) (L.map J) (R.map J) (carry J lt) su' na' t' nb

theorem agree (A : Numeric Γ) (L : RowAt Γ k p q z x y) (R : RowAt Γ l r s z i j) :
    Pf Γ (.eq k l) (2^223+2^221) := by
  have t := Sum.trichotomy A L.index R.index
  let p := HF.Formula.mem k l
  let q := HF.Formula.mem l k
  let e := HF.Formula.eq k l
  have a : Pf (p :: Γ) e (2^223+2^220+12) := by
    have c := Force.addContext Γ p
    have z := disjoint (A.map c) (L.map c) (R.map c) (get List.mem_cons_self)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  have w : Pf (q :: Γ) e (2^223+2^220+12) := by
    have c := Force.addContext Γ q
    have z := disjoint (A.map c) (R.map c) (L.map c) (get List.mem_cons_self)
    exact (extra (e.imp .bot) z).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)
  let H := orF e q
  have step : Pf (H :: Γ) e (2^223+2^220+100) := by
    have he : Pf (e :: H :: Γ) e 0 := get List.mem_cons_self
    have hq : Pf (q :: H :: Γ) e (2^223+2^220+12) :=
      w.weaken (fun _ h => (List.mem_cons.mp h).elim (fun t => List.mem_cons.mpr (Or.inl t))
        (fun t => .tail _ (.tail _ t)))
    exact pad (splitAt (get (p:=H) (d:=0) List.mem_cons_self) he hq (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt t a step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

/-! # Equality of both coordinates on the same square interval

At equal indices congruence and functionality identify both the
initial square and the midpoint. Opposite halves are incompatible
since one output is strictly below the midpoint and the other is
at least the midpoint. On the same half, cancel the common initial
summand, transporting the addition graph across its equality first.
-/

open private Line.rename_plus Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair.LeftProof (sameAdd sameMul)

private theorem arguments (E : Env Γ) (a : Pf Γ (.eq x i) d)
    (b : Pf Γ (.eq y j) d) (z : Fin n) :
    AddAdvance.Agree Γ (three x y z) (three i j z) (d+12) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
  · exact ⟨pad a (by omega),pad (E.symm a) (by omega)⟩
  · exact ⟨pad b (by omega),pad (E.symm b) (by omega)⟩
  exact ⟨pad (E.refl z) (by omega),pad (E.refl z) (by omega)⟩

private theorem squareEq (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) (a : Pf Γ (.eq k l) 0) :
    Pf Γ (.eq p r) 40000 := by
  have E := A.facts.data.basis.env
  have h := arguments E a a p
  have w := AddAdvance.congrFull E (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide) _ _ h (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at w
  have b : Pf Γ (prodF l l p) 5000 := pad (ap w L.square) (by decide)
  let P := prodF l l p
  have B := (A.map (Force.addContext Γ P)).facts
  have e := sameMul (x:=l) (y:=l) (u:=p) B.data B.compare
    (get List.mem_cons_self) (extra P (pad R.square (by decide)))
  exact pad (e.inlineProof b) (by decide)

private theorem sumMove (E : Env Γ) (a : Pf Γ (.eq x i) d)
    (b : Pf Γ (.eq y j) d) (v : Pf Γ (plus x y z) 48) :
    Pf Γ (plus i j z) (d+5000) := by
  have h := arguments E a b z
  have w := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth]; decide) _ _ h (by omega)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at w
  exact pad (ap w v) (by omega)

private theorem middleEq (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) (a : Pf Γ (.eq k l) 0) (b : Pf Γ (.eq p r) 40000) :
    Pf Γ (.eq q s) 135000 := by
  have w := sumMove A.facts.data.basis.env b (pad a (by decide)) L.middle
  let P := plus r l q
  have B := (A.map (Force.addContext Γ P)).facts
  have e := sameAdd (x:=r) (y:=l) (u:=q) B.data B.compare (get List.mem_cons_self) (extra P R.middle)
  exact pad (e.inlineProof w) (by decide)

private theorem lastEq (A : Numeric Γ) (a : Pf Γ (.eq p q) 135000)
    (l : Pf Γ (plus p x z) 48) (r : Pf Γ (plus q i z) 48) :
    Pf Γ (.eq x i) 750000 := by
  have E := A.facts.data.basis.env
  have w := sumMove E a (pad (E.refl x) (by decide)) l
  let P := plus q x z
  have e := Sum.cancel (i:=x) (A.map (Force.addContext Γ P)) (get List.mem_cons_self) (extra P r)
  exact pad (e.inlineProof w) (by decide)

private theorem conflict (A : Numeric Γ) (lt : Pf Γ (.mem z q) 600000)
    (eq : Pf Γ (.eq q s) 135005) (t : Pf Γ (plus s x z) 48) : Pf Γ .bot 750000 := by
  have E := A.facts.data.basis.env
  have e := ap (E.mem (E.refl z) eq) lt
  have v := Strict.strictWeak A.facts (Difference.guards t).1 (pad (plusNumber t) (by decide))
    e (first A t)
  have no : Deriv Γ (.all (.all (.imp (.mem 1 0) (.imp (.mem 0 1) .bot)))) 0 0 :=
    .hyp A.facts.data.basis.reg
  exact ((((no.allE z).allE z).mp v).mp v).enlarge (of_decide_eq_true rfl) (by decide)

private theorem absurdEq (h : Pf Γ .bot 750000) : Pf Γ (.eq x y) 760000 :=
  (extra ((HF.Formula.eq x y).imp .bot) h).impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem atIndex (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) (a : Pf Γ (.eq k l) 0) :
    Pf Γ (.eq x i) 760000 ∧ Pf Γ (.eq y j) 760000 := by
  have b := squareEq A L R a
  have e := middleEq A L R a b
  have l := L.middle
  have r := R.middle
  cases L.part with
  | low x t w =>
    cases R.part with
    | low i h v => exact ⟨pad (lastEq A (pad b (by decide)) w v) (by decide),pad a (by decide)⟩
    | high j h v =>
      have f := conflict A (Sum.strict A t w l) (pad e (by decide)) v
      exact ⟨absurdEq f,absurdEq f⟩
  | high y t w =>
    cases R.part with
    | low i h v =>
      have f := conflict A (Sum.strict A h v r) (A.facts.data.basis.env.symm e) w
      exact ⟨absurdEq f,absurdEq f⟩
    | high j h v => exact ⟨pad a (by decide),pad (lastEq A e w v) (by decide)⟩

theorem coords (A : Numeric Γ) (L : RowAt Γ k p q z x y)
    (R : RowAt Γ l r s z i j) :
    Pf Γ (.eq x i) (2^223+2^221+760000) ∧ Pf Γ (.eq y j) (2^223+2^221+760000) := by
  have w := agree A L R
  have c := Force.addContext Γ (.eq k l)
  obtain ⟨b,e⟩ := atIndex (A.map c) (L.map c) (R.map c) (get List.mem_cons_self)
  exact ⟨b.inlineProof w,e.inlineProof w⟩

end Q5Bounds.Frontend.SetProof.Row.MP.Tag.Shell
end
