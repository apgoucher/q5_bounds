import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRing
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagSquare

/-! The address of a child stays within the old limit. Use the two
pair intervals in the pure arithmetic context of the path, keeping
the two old zero arguments opaque. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Grow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf ap get extra pad)
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open Unpair (plusMap before plusNumber splitAt)
open Values (carry bind room fit)
open GraphKit (depth depth_and depth_ex)
open Tag.Shell (RowAt)
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
open private Input.compare from Q5Bounds.Q5.Lower.Frontend.CodeRowInputOrder
open private Values.lower Values.upper from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitPair
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair Line.rename_plus Line.rename_prod
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o : Fin n}

theorem laws (A : Base Γ) : ∀ u ∈ MP.laws, Order.closed n u ∈ Γ :=
  fun _ h => A.closed _ (.tail _ h)

theorem comparisons (A : Base Γ) : Unpair.Comparisons Γ :=
  ⟨laws A _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ List.mem_cons_self))))))))))))))))))))))))))))))))))))), laws A _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))⟩

theorem trichotomy (A : Base Γ) (ni : Pf Γ (number i) 512)
    (nj : Pf Γ (number j) 512) : Pf Γ (Recognize.compareAt i j) 3768 :=
  Input.compare A.facts.data (comparisons A) (laws A _ (.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ ((.tail _ (List.mem_cons_self))))))))))))))))) ni nj

theorem squares (A : Base Γ) (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (l : Pf Γ (before a b) 48) (x : Pf Γ (prodF a a p) 48)
    (y : Pf Γ (prodF b b q) 24) : Pf Γ (before p q) (2^222+128) := by
  have D := A.facts.data
  refine pad (Values.pick (p:=before p q) (e:=2^222) Values.mulSize (D.mulAt na nb)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f g t nt h
  have B := A.map g
  have F := B.facts
  have lt : Pf Δ (before (f a) (f b)) 48 := carry g l
  have u : Pf Δ (prodF (f a) (f b) t) 48 := pad h (by decide)
  have v := Commutative.mul F.data F.compare F.left F.addInd F.ind (Values.num g na) (Values.num g nb) u
  have J : DecoderArithmetic.Monotone.Ind Δ := laws B _ (.tail _ List.mem_cons_self)
  have left := DecoderArithmetic.Monotone.mul F J lt (Unpair.prodMap g x) u
  let P := prodF (f b) (f a) t
  have c := Force.addContext Δ P
  have r := DecoderArithmetic.Monotone.mul (x:=f b) (u:=t) (F.map c)
    (Values.closedMap c J) (extra P lt) (get List.mem_cons_self) (extra P (pad (Unpair.prodMap g y) (by decide)))
  exact Commutative.chain (x:=f p) (t:=t) (z:=f q) F.data F.difference
    (pad nt (by decide)) (Values.num g (Commutative.mulNumber y))
    (pad left (by decide)) (pad (r.inlineProof v) (by decide))

def CaseAt (Γ : List (HF.Formula n)) (x y z u v : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ k p q, RowAt Δ k p q (f z) (f x) (f y) →
    Pf Δ (before (f u) (f v)) d

theorem lowCase (A : Base Γ) (h : Pf Γ (Unpair.lower x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (before u v) (d+3000) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (Unpair.lower x y z) ≤ AddSeed.K := by rw [price,Unpair.lowerDepth]; decide
  have l : Pf Γ (.mem x y) 24 := h.left r
  have sz : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := p :: Γ.map (rename Fin.succ)
  have a : Pf Δ p 0 := get List.mem_cons_self
  have k := bind Γ p
  have B := A.map k
  have w := fit (sz.trans (by decide))
  have m : Pf Δ (prodF y.succ y.succ 0) 24 := a.left w
  have s : Pf Δ (plus 0 x.succ z.succ) 48 := pad (a.right w) (by decide)
  have t : Pf Δ (MulAdvance.product y.succ y.succ 0) 24 := m
  have ny : Pf Δ (number y.succ) 512 := pad (t.left
    (show price (MulAdvance.product y.succ y.succ 0) ≤ AddSeed.K by
      rw [price,MulAdvance.productDepth]; decide)) (by decide)
  have g := B.facts.data.sum (Commutative.mulNumber m) ny
  have b : Pf Δ (before u.succ v.succ) (max 2076 d+48) := by
    refine Values.pick (p:=before u.succ v.succ) Values.addSize g (of_decide_eq_true rfl) ?_
    intro a Ω f j q _ e
    have e' : Pf Ω (plus (f 0) (f y.succ) q) 48 := pad e (by decide)
    have lt := carry (Force.comp k j) l
    exact use (Force.comp k j) (f y.succ) (f 0) q
      ⟨Unpair.prodMap j m,e',.low _ lt (plusMap j s)⟩
  exact pad ((h.right r).exE (p:=p) (q:=before u v) b
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by omega)

private theorem reverseOrder (A : Base Γ) (nx : Pf Γ (number x) 512)
    (ny : Pf Γ (number y) 512) (h : Pf Γ (.imp (.mem x y) .bot) 24) :
    Pf Γ (before y x) 4000 := by
  let t := HF.Formula.eq x y
  let q := HF.Formula.mem y x
  have s : Pf Γ (orF t q) 3769 := ap (trichotomy A nx ny) h
  have a : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have b : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have l : Pf (t :: Γ) (before y x) 7 := Unpair.right ((A.facts.data.basis.env.push t).symm a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r : Pf (q :: Γ) (before y x) 13 := Unpair.left b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt s l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem highCase (A : Base Γ) (h : Pf Γ (Unpair.upper x y z) 0)
    (use : CaseAt Γ x y z u v d) :
    Pf Γ (before u v) (d+5000) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have sz : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  let Δ := Unpair.twoOpen Γ p
  have a : Pf Δ p 0 := get List.mem_cons_self
  have rp := fit (sz.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have m : Pf Δ (prodF x.succ.succ x.succ.succ 1) 24 := a.left rp
  have i : Pf Δ (plus 1 x.succ.succ 0) 48 := (a.right rp).left rq
  have j : Pf Δ (plus 0 y.succ.succ z.succ.succ) 48 := (a.right rp).right rq
  have l : Pf Γ (.imp (.mem x y) .bot) 24 := h.left r
  have e := reverseOrder (A.map k) (Difference.guards i).2 (Difference.guards j).2 (carry k l)
  let P := before y.succ.succ x.succ.succ
  have c := Force.addContext Δ P
  have w := use (Force.comp k c) x.succ.succ 1 0
    ⟨extra P m,extra P i,.high _ (get List.mem_cons_self) (extra P j)⟩
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have t := b.exE (q:=before u.succ v.succ) (w.inlineProof e)
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=before u v) t
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by omega)

theorem expose (A : Base Γ) (h : Pf Γ (pairF x y z) 0)
    (use : CaseAt Γ x y z u v d) : Pf Γ (before u v) (d+5100) := by
  let l := Unpair.lower x y z
  let w := Unpair.upper x y z
  have t : Pf Γ (orF l w) 0 := h
  have a := Force.addContext Γ l
  have b := Force.addContext Γ w
  have g := lowCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map a)
    (get List.mem_cons_self) (fun k => use (Force.comp a k))
  have j := highCase (x:=x) (y:=y) (z:=z) (u:=u) (v:=v) (d:=d) (A.map b)
    (get List.mem_cons_self) (fun k => use (Force.comp b k))
  exact pad (splitAt t g j (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)
    (of_decide_eq_true rfl)) (by omega)

theorem first (A : Base Γ) (h : Pf Γ (plus x y z) 48) : Pf Γ (before x z) 22150 :=
  Commutative.firstSum A.facts.data A.facts.compare A.facts.difference h

theorem chain (A : Base Γ) (ny : Pf Γ (number y) 512) (nz : Pf Γ (number z) 512)
    (a : Pf Γ (before x y) d) (b : Pf Γ (before y z) e) :
    Pf Γ (before x z) (d+(e+2^222)) := by
  let p := before x y
  let q := before y z
  have B := A.map (Force.comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q))
  have k := Commutative.chain (x:=x) B.facts.data B.facts.difference
    (extra q (extra p ny)) (extra q (extra p nz))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (k.inlineProof (extra p b)).inlineProof a

theorem low (A : Base Γ) (R : RowAt Γ k p q z x y) :
    Pf Γ (before p z) (2^223) := by
  have v := R.value
  have h := R.middle
  cases R.part with
  | low x l t => exact pad (first A t) (by decide)
  | high y l t => exact pad (chain A (pad (plusNumber h) (by decide)) v (first A h)
      (first A t)) (by decide)

theorem fixed (A : Base Γ) (a : Pf Γ (before x y) d)
    (l : Pf Γ (prodF z x i) e) (r : Pf Γ (prodF z y j) m) :
    Pf Γ (before i j) (d+(e+(m+2^19))) := by
  let p := before x y
  let q := prodF z x i
  let s := prodF z y j
  have B := A.map (Force.comp (Force.addContext Γ p) (Force.comp (Force.addContext (p :: Γ) q)
    (Force.addContext (q :: p :: Γ) s)))
  have h := DecoderArithmetic.Monotone.mul (x:=z) (j:=x) (i:=y) (u:=i) (v:=j)
    B.facts (laws B _ (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((h.inlineProof (extra q (extra p r))).inlineProof (extra p l)).inlineProof a

theorem toSquare (A : Base Γ) (g : Pf Γ (prodF y y u) 24)
    (s : Pf Γ (plus u y v) 48) (h : Pf Γ (.mem y k) 24) (p : Pf Γ (prodF k k w) 24)
    (nk : Pf Γ (number k) 512) : Pf Γ (before v w) (2^224) := by
  have F := A.facts
  have ny := (Difference.guards s).2
  refine pad (Values.pickSucc (p:=before v w) (e:=2^223+1024) F.data ny (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i j _ sj
  have B := A.map i
  have H := B.facts
  have lt := Unpair.successorBelow H.data (comparisons B) sj (Values.num i nk) (carry i h)
  have mul := H.left.atRow (pad sj (by decide)) (pad (Unpair.prodMap i g) (by decide))
    (pad (plusMap i s) (by decide))
  refine pad (Values.pick (p:=before (f v) (f w)) (e:=2^223) Values.mulSize
    (H.data.mulAt (Values.num i ny) (Values.num i nk)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Θ u' a t nt mid
  have C := B.map a
  have G := C.facts
  have z : Pf Θ (prodF (u' (f y)) (u' (f k)) t) 24 := mid
  have p' := Unpair.prodMap (Force.comp i a) p
  have left : Pf Θ (before (u' j) (u' (f k))) 4096 := pad (carry a lt) (by decide)
  have ry : Pf Θ (before (u' (f y)) (u' (f k))) 37 :=
    Unpair.left (carry (Force.comp i a) h) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  let z' := prodF (u' j) (u' (f y)) (u' (f v))
  have first := (G.map (Force.addContext Θ z')).mulAt (x:=u' j) (y:=u' (f y)) (z:=u' (f v))
    (get List.mem_cons_self)
  have first := first.inlineProof (Unpair.prodMap a mul)
  have l := fixed C left first z
  have r := fixed C ry (G.mulAt (pad z (by decide))) p'
  exact pad (chain C (pad nt (by decide)) (Commutative.mulNumber p') l r) (by decide)

theorem middle (A : Base Γ) (g : Pf Γ (prodF y y u) 24)
    (s : Pf Γ (plus u y v) 48) (h : Pf Γ (.mem y t) 24)
    (a : Pf Γ (pairF t b z) 0) : Pf Γ (before v z) (2^227) := by
  refine pad (expose (x:=t) (y:=b) (z:=z) (d:=2^226) A a ?_) (by decide)
  intro m Δ f i k p q R
  have B := A.map i
  have lt : Pf Δ (.mem (f y) k) 65536 := by
    have a := R.middle
    cases R.part with
    | low x l w =>
      exact Difference.trans B.facts.data B.facts.difference (Difference.guards w).2
        (Difference.guards a).2 (pad (carry i h) (by decide)) (pad l (by decide))
    | high _ _ _ => exact pad (carry i h) (by decide)
  let H := HF.Formula.mem (f y) k
  have j := Force.addContext Δ H
  have e := toSquare (B.map j) (extra H (Unpair.prodMap i g)) (extra H (plusMap i s))
    (get List.mem_cons_self) (extra H R.square) (extra H R.index)
  exact pad (chain B (Commutative.mulNumber R.square) R.value (e.inlineProof lt) (low B R))
    (by decide)

theorem outer (A : Base Γ) (ny : Pf Γ (number y) 512) (g : Pf Γ (prodF y y v) 24)
    (h : Pf Γ (before y t) 48) (a : Pf Γ (pairF b t z) 0) :
    Pf Γ (before v z) (2^227) := by
  refine pad (expose (x:=b) (y:=t) (z:=z) (d:=2^226) A a ?_) (by decide)
  intro m Δ f i k p q R
  have B := A.map i
  have lt : Pf Δ (before (f y) k) (2^223) := by
    have a := R.middle
    have t : Pf Δ (before (f y) (f t)) 48 := carry i h
    cases R.part with
    | low _ _ _ => exact pad t (by decide)
    | high x l w =>
      exact pad (chain B (Difference.guards w).2 (Difference.guards a).2 t l) (by decide)
  let H := before (f y) k
  have j := Force.addContext Δ H
  have e := squares (B.map j) (extra H (Values.num i ny)) (extra H R.index)
    (get List.mem_cons_self) (extra H (pad (Unpair.prodMap i g) (by decide))) (extra H R.square)
  exact pad (chain B (Commutative.mulNumber R.square) R.value (e.inlineProof lt) (low B R))
    (by decide)

theorem outputGuard (g : Pf Γ (pairF x y z) 48) : Pf Γ (number z) 2048 := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have h : Pf Γ (orF l u) 48 := g
  have low : Pf (l :: Γ) (number z) 1024 := by
    let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
    have a : Pf (p :: (l :: Γ).map (rename Fin.succ)) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have b := a.right (fit (d.trans (by decide)))
    have v := plusNumber (x:=0) (y:=x.succ) (z:=z.succ) b
    have r : Pf (l :: Γ) l 0 := get List.mem_cons_self
    exact pad ((r.right (show price l ≤ AddSeed.K by unfold l; rw [price,Unpair.lowerDepth]; decide)).exE (p:=p) (q:=number z) v
      (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  have high : Pf (u :: Γ) (number z) 1024 := by
    let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
    let p := andF (prodF x.succ.succ x.succ.succ 1) q
    have a : Pf (Unpair.twoOpen (u :: Γ) p) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have dq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
    have w := (a.right (fit (d.trans (by decide)))).right dq
    have v := plusNumber (x:=0) (y:=y.succ.succ) (z:=z.succ.succ) w
    have b : Pf (ex p :: (u :: Γ).map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
    have c := b.exE (q:=number z.succ) v (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
    have r : Pf (u :: Γ) u 0 := get List.mem_cons_self
    exact pad ((r.right (show price u ≤ AddSeed.K by unfold u; rw [price,Unpair.upperDepth]; decide)).exE (p:=ex p) (q:=number z) c
      (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt h low high (by rw [Unpair.lowerDepth];decide)
    (by rw [Unpair.upperDepth];decide) (of_decide_eq_true rfl)) (by decide)

private theorem branch {P Q : HF.Formula n} (u : Pf (P :: Γ) Q (2^231)) (v : Pf (P.imp .bot :: Γ) Q (2^231))
    (a : depth P ≤ 100) (b : depth Q ≤ 2000) : Pf Γ Q (2^232) := by
  let t := Q.imp .bot
  have k : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have n := ((extra P k).mp (u.weaken (Θ:=P :: t :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=t :: Γ) (fun _ i => .tail _ i)).mp n)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [t,price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

open private DecoderArithmetic.Path.boundMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (addr)
open GraphKit (depth_rename)

theorem small (y l : Fin n) : depth (DecoderArithmetic.Path.bound y l) ≤ 2000 := by
  have k := (sizes y l y y).1
  rw [DecoderArithmetic.Path.point,depth_and] at k
  omega

theorem high (h : Pf Γ (.imp (.mem x y) .bot) 26)
    (m : Pf Γ (prodF x x u) 826) (s : Pf Γ (plus u x v) 4098)
    (t : Pf Γ (plus v y z) (2^221)) : Pf Γ (pairF x y z) (2^222) := by
  let H := HF.Formula.imp (.mem x y) .bot
  let M := prodF x x u
  let S := plus u x v
  let T := plus v y z
  have w : Pf (T :: S :: M :: H :: Γ) (Values.rel Values.pair x y z) 122 :=
    Values.upper (u:=u) (v:=v) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  rw [Values.asPair] at w
  have a := ((w.inlineProof (extra S (extra M (extra H t)))).inlineProof
    (extra M (extra H s))).inlineProof (extra H m)
  exact pad (a.inlineProof h) (by decide)

theorem out (A : Base Γ) (e : Pf Γ (empty o) 24)
    (inner : Pf Γ (pairF y o v) (2^222)) (last : Pf Γ (pairF o v z) (2^222))
    (h : Pf Γ (.mem z l) (2^229)) : Pf Γ (DecoderArithmetic.Path.bound y l) (2^231) := by
  have E := A.facts.data.basis.env
  have no := pad (Commutative.emptyNumber E e) (show 184 ≤ 512 by decide)
  have t := Unpair.sumZero E (pad no (by decide)) e
  have b := high (x:=o) ((e.allE o).enlarge (of_decide_eq_true rfl) le_rfl)
    (Commutative.productSeed E no e) t (pad t (by decide))
  let ρ := two y l
  have a : Trace Γ ρ AddSeed.K (2^229) (.lit 0) o :=
    .lit 0 (by rw [numeralF]; exact pad e (by decide))
  have c : Trace Γ ρ AddSeed.K (2^229) (.var 0) y := .var 0 (pad (E.refl _) (by decide))
  have d : Trace Γ ρ AddSeed.K (2^229) (.var 1) l := .var 1 (pad (E.refl _) (by decide))
  have r : Trace Γ ρ AddSeed.K (2^229) (addr 0) z :=
    .pair a (.pair c (.pair a a (pad b (by decide))) (pad inner (by decide))) (pad last (by decide))
  exact pad (r.less d h (fit ((small y l).trans (by decide)))) (by decide)

theorem finish (A : Base Γ) (e : Pf Γ (empty o) 24)
    (g : Pf Γ (prodF y y u) 24) (s : Pf Γ (plus u y v) 48)
    (j : Pf Γ (prodF v v c) 24) (h : Pf Γ (.mem y t) 24)
    (a : Pf Γ (pairF t b z) 0) (p : Pf Γ (pairF x z w) 0)
    (nw : Pf Γ (number w) 512) (nl : Pf Γ (number l) 512)
    (lt : Pf Γ (.mem w l) 512) : Pf Γ (DecoderArithmetic.Path.bound y l) (2^232) := by
  have F := A.facts
  have E := F.data.basis.env
  have nv : Pf Γ (number v) 512 := pad (plusNumber s) (by decide)
  have v0 := Unpair.sumZero E (pad nv (by decide)) e
  have inner := high (x:=y) ((e.allE y).enlarge (of_decide_eq_true rfl) le_rfl)
    (pad g (by decide)) (pad s (by decide)) (pad v0 (by decide))
  have m := middle A g s h a
  let P := before v z
  have k := Force.addContext Γ P
  have bound := (outer (A.map k) (extra P nv) (extra P j) (get List.mem_cons_self)
    (extra P p)).inlineProof m
  have lc := Strict.weakStrict F nw nl bound lt
  let V := HF.Formula.mem o v
  let N := V.imp .bot
  refine branch (P:=V) ?_ ?_ (of_decide_eq_true rfl) (small y l)
  · let R := plus c o c
    have add := Unpair.sumZero E (pad (Commutative.mulNumber j) (by decide)) e
    have b' : Pf (R :: V :: Γ) (Values.rel Values.pair o v c) 97 :=
      Values.lower (u:=c) (get (.tail _ List.mem_cons_self)) (extra R (extra V j)) (get List.mem_cons_self)
    rw [Values.asPair] at b'
    exact out (A.map (Force.addContext Γ V)) (extra V e) (extra V inner)
      (pad (b'.inlineProof (extra V add)) (by decide)) (pad (extra V lc) (by decide))
  · have no := pad (Commutative.emptyNumber E e) (show 184 ≤ 512 by decide)
    have s₀ := Unpair.sumZero E (pad no (by decide)) e
    let R := plus v o v
    have add := (F.map (Force.addContext Γ R)).addAt (x:=v) (y:=o) (z:=v) (get List.mem_cons_self)
    have b' := high (x:=o) (y:=v) (get (Γ:=N :: Γ) List.mem_cons_self)
      (extra N (Commutative.productSeed E no e)) (extra N s₀)
      (pad (extra N (add.inlineProof v0)) (by decide))
    have c' := Commutative.square F.data F.compare F.left F.addInd F.ind F.difference nv (pad j (by decide))
    have r := Strict.weakStrict F (Commutative.mulNumber j) nl c' lc
    exact out (A.map (Force.addContext Γ N)) (extra N e) (extra N inner) b'
      (pad (extra N r) (by decide))

theorem atGraphs (A : Base Γ) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (.mem y t) 24) (a : Pf Γ (pairF t b z) 0) (p : Pf Γ (pairF x z w) 0)
    (nw : Pf Γ (number w) 512) (nl : Pf Γ (number l) 512)
    (lt : Pf Γ (.mem w l) 512) : Pf Γ (DecoderArithmetic.Path.bound y l) (2^232+192) := by
  refine Values.pickZero (e:=2^232+144) A.facts.data ((small ..).trans (by decide)) ?_
  intro m Δ f i o _ e
  rw [DecoderArithmetic.Path.boundMap]
  have B := A.map i
  have n := Values.num i ny
  refine Values.pick (e:=2^232+96) Values.mulSize (B.facts.data.mulAt n n)
    ((small ..).trans (by decide)) ?_
  intro k Θ g j u nu sq
  rw [DecoderArithmetic.Path.boundMap]
  have C := B.map j
  refine Values.pick (e:=2^232+48) Values.addSize (C.facts.data.sum (pad nu (by decide)) (Values.num j n))
    ((small ..).trans (by decide)) ?_
  intro d Φ r b' v nv s
  rw [DecoderArithmetic.Path.boundMap]
  have D := C.map b'
  have n' : Pf Φ (number v) 512 := pad nv (by decide)
  refine Values.pick (e:=2^232) Values.mulSize (D.facts.data.mulAt n' n')
    ((small ..).trans (by decide)) ?_
  intro l' Λ l₀ c q _ m
  rw [DecoderArithmetic.Path.boundMap]
  have u₀ := Force.comp b' c
  have v₀ := Force.comp j u₀
  have w₀ := Force.comp i v₀
  have p' := carry w₀ p
  have a' := carry w₀ a
  rw [Line.rename_pair] at p' a'
  have sq' : Pf Θ (prodF (g (f y)) (g (f y)) u) 24 := sq
  have s' : Pf Φ (plus (r u) (r (g (f y))) v) 48 := pad s (by decide)
  have sq'' := Unpair.prodMap u₀ sq'
  have nw' := Values.num w₀ nw
  have nl' := Values.num w₀ nl
  have s'' := plusMap c s'
  exact finish (A.map w₀) (o:=l₀ (r (g o))) (carry v₀ e)
    sq'' s'' m (carry w₀ h) a' p' nw' nl' (carry w₀ lt)

def mid (t z : Fin n) :=
  (Source.Forcing.Arithmetic.Test.Definable.Term.pair (.var 0) (.pair (.lit 0) (.lit 0))).compile (two t t) z

def code (t z : Fin n) := (addr 0).compile (two t t) z

def litPair (z : Fin n) := (Source.Forcing.Arithmetic.Test.Definable.Term.pair (.lit 0) (.lit 0)).compile (two z z) z

theorem midEq (t z : Fin n) :
    mid t z = ex (ex (andF (.eq 1 t.succ.succ) (andF (litPair 0) (pairF 1 0 z.succ.succ)))) := rfl

theorem codeEq (t z : Fin n) :
    code t z = ex (ex (andF (numeralF 1 0) (andF (mid t.succ.succ 0) (pairF 1 0 z.succ.succ)))) := rfl

theorem boundEq (t l : Fin n) :
    DecoderArithmetic.Path.bound t l = ex (ex (andF (code t.succ.succ 1)
      (andF (.eq 0 l.succ.succ) (.mem 1 0)))) := rfl

private theorem readTwo {P Q R : HF.Formula (n+2)} (h : Pf Γ (ex (ex (andF P (andF Q R)))) d)
    (sm : depth (ex (ex (andF P (andF Q R)))) ≤ 2000)
    (use : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ Q 48 → Pf Δ R 48 → depth P ≤ 2000 → depth Q ≤ 2000 →
      Pf Δ (DecoderArithmetic.Path.bound y.succ.succ l.succ.succ) e) :
    Pf Γ (DecoderArithmetic.Path.bound y l) (max d (e+96)+3) := by
  let p := andF P (andF Q R)
  have g : Pf (p :: Γ.map (rename (Prepared.shiftSlots n 2))) p 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=p) (v:=DecoderArithmetic.Path.bound y l) h ?_
    (room (sm.trans (by decide))) (room ((small ..).trans (by decide)))
  rw [DecoderArithmetic.Path.boundMap]
  rw [depth_ex,depth_ex] at sm
  have b := fit (p:=andF P (andF Q R)) (by omega)
  rw [depth_and] at sm
  have c := fit (p:=andF Q R) (by omega)
  rw [depth_and] at sm
  exact use (fun _ i => .tail _ (List.mem_map_of_mem i)) (g.left b) ((g.right b).left c)
    ((g.right b).right c) (by omega) (by omega)

theorem atParent (A : Base Γ) (ny : Pf Γ (number y) 512) (nl : Pf Γ (number l) 512)
    (h : Pf Γ (.mem y t) 0) (b : Pf Γ (DecoderArithmetic.Path.bound t l) 0) :
    Pf Γ (DecoderArithmetic.Path.bound y l) (2^233) := by
  have s := small t l
  rw [boundEq] at b s
  refine pad (readTwo (y:=y) (l:=l) (e:=2^232+20000) b s ?_) (by decide)
  intro Δ i g el lt sg _
  rw [codeEq] at g sg
  refine pad (readTwo (y:=y.succ.succ) (l:=l.succ.succ) (e:=2^232+19000) g sg ?_) (by decide)
  intro Θ j _ m out _ sm
  rw [midEq] at m sm
  refine pad (readTwo (y:=y.succ.succ.succ.succ) (l:=l.succ.succ.succ.succ)
    (e:=2^232+18000) m sm ?_) (by decide)
  intro Ξ k eq _ inn _ _
  have u := Force.comp j k
  have v := Force.comp i u
  have B := A.map v
  have E := B.facts.data.basis.env
  have ll : Pf Ξ (.eq 4 l.succ.succ.succ.succ.succ.succ) 48 := carry u el
  have mm : Pf Ξ (.mem 5 4) 48 := carry u lt
  have y' : Pf Ξ (.mem y.succ.succ.succ.succ.succ.succ t.succ.succ.succ.succ.succ.succ) 0 := carry v h
  have out' := carry k out
  rw [Line.rename_pair] at out'
  have earlier := ap (E.mem (E.refl _) (E.symm eq)) y'
  have upper := ap (E.mem (E.refl _) ll) mm
  let P := pairF (1 : Fin (n+6)) 0 2
  let Q := pairF (3 : Fin (n+6)) 2 5
  let R := number (5 : Fin (n+6))
  let S := HF.Formula.mem y.succ.succ.succ.succ.succ.succ 1
  have ext := Force.comp (Force.addContext Ξ P) (Force.comp (Force.addContext (P :: Ξ) Q)
    (Force.comp (Force.addContext (Q :: P :: Ξ) R) (Force.addContext (R :: Q :: P :: Ξ) S)))
  have ny' := Values.num ext (Values.num v ny)
  have nl' := Values.num ext (Values.num v nl)
  have q := atGraphs (t:=1) (b:=0) (z:=2) (x:=3) (w:=5) (B.map ext)
    ny' (get List.mem_cons_self)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) nl'
    (pad (extra S (extra R (extra Q (extra P upper)))) (by decide))
  have z := ((q.inlineProof (extra R (extra Q (extra P earlier)))).inlineProof
    (extra Q (extra P (outputGuard out')))).inlineProof (extra P out')
  exact pad (z.inlineProof inn) (by decide)

theorem growth : Growth := by
  intro n Γ y t l A ny _ nl h b
  let P := number y
  let Q := number l
  let R := HF.Formula.mem y t
  let S := DecoderArithmetic.Path.bound t l
  have ext := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) Q)
    (Force.comp (Force.addContext (Q :: P :: Γ) R) (Force.addContext (R :: Q :: P :: Γ) S)))
  have q := atParent (y:=y) (t:=t) (l:=l) (A.map ext)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have m := q.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have z := ((m.inlineProof (Strong.extra R (Strong.extra Q (Strong.extra P b)))).inlineProof
    (Strong.extra Q (Strong.extra P h))).inlineProof (Strong.extra P nl)
  exact Strong.pad (z.inlineProof ny) (by decide)

theorem fromPull (Q : Pull) : Extend := byCancellation growth Q

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Grow
end
