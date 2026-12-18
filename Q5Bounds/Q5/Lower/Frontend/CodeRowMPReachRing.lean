import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachProduct
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeRaw

/-! The MP test also pays for numerical induction without a region
witness. Collapse all four agreement parameters to a single value.
Agreement is reflexive and the test itself supplies the number guard
for the induction hypothesis. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B : Fin n}

open private DecoderArithmetic.Values.Cut DecoderArithmetic.Values.Cut.mk DecoderArithmetic.Values.Cut.finish
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitInduction

def pred : HF.Formula 2 := rename (Fin.cases 0 (fun _ => 1)) mpTest

theorem predSmall : depth pred ≤ 1000 := by rw [pred,depth_rename,DecoderLookup.mpDepth]; decide

theorem testEq (x i : Fin n) : Values.test pred x i = Strong.test mpTest (fun _ => x) i := by
  rw [Values.test,pred,Line.rename_comp,Strong.test]
  exact congrArg (fun f => rename f mpTest) (funext (Fin.cases rfl fun _ => rfl))

theorem rowEq (x i : Fin n) :
    Values.test pred x i = andF (ringAt i) (andF (number i) (prefixAt (fun _ => x) i)) := by
  rw [testEq,combined]

private theorem separate (a : Base Γ) (X x : Fin n) : Pf Γ (Values.subset pred X x) 10 := by
  have paid : Order.closed n (RawSeparate.sepF mpTest) ∈ Γ :=
    a.closed _ (.tail _ List.mem_cons_self)
  rw [Strong.sepShape] at paid
  let σ : Fin 5 → Fin n := Fin.cases X (fun _ => x)
  have t := Iteration.applyFive (p:=Strong.subset mpTest 0 Fin.succ) (k:=AddSeed.K) paid
    ((Nat.add_le_add_left (by decide : 20 ≤ 64) _).trans
      (room ((Strong.subsetSize (DecoderLookup.mpDepth.le.trans (by decide)) _ _).trans (by decide)))) σ
  rw [Strong.subset,Line.rename_ex,Strong.renameLaw] at t
  simp only [Values.subset,Values.law,Values.row,Values.part,testEq,Strong.law,Strong.row,Strong.part] at t ⊢
  exact t

private theorem identityAt (p q : HF.Formula (n+1)) (r : HF.Formula (n+2))
    (hp : depth p ≤ 20) (hq : depth q ≤ 20) (hr : depth r ≤ 30) :
    Pf Γ (.all (.imp p (.imp q (.all (DecoderLookup.iffF r r))))) 48 := by
  let H := (q :: p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have a : Pf (r :: H) r 0 := get List.mem_cons_self
  have h : Pf H (r.imp r) 2 := a.impI.enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have g := h.andI h (fit (by rw [depth_and,depth]; omega))
  apply g.allI.impI.impI.allI.enlarge _ (by decide)
  simp only [price,depth,depth_and,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

private theorem identity (x i : Fin n) : Pf Γ (prefixAt (fun _ => x) i) 48 := by
  rw [prefixAt,Strong.beforeAt,Strong.agreementAt]
  apply identityAt
  · rw [depth]; decide
  · rw [depth]; decide
  · rw [DecoderLookup.entryDepth]; decide

private theorem emit (x : Fin n) (ni : Pf Γ (number i) 600)
    (k : Pf Γ (ringAt i) (2^223)) :
    Pf Γ (Values.test pred x i) (2^224) := by
  rw [rowEq]
  have g := identity (Γ:=Γ) x i
  have a := ni.andI g (fit (by rw [depth_and,DecoderLookup.numberDepth,prefixDepth]; decide))
  exact pad (k.andI a (fit (by rw [depth_and,ringDepth,depth_and,DecoderLookup.numberDepth,prefixDepth]; decide))) (by decide)

private theorem bridge (A : Base Γ) (s : Pf Γ (successor i j) 24)
    (h : Pf Γ (Values.test pred x i) 51) : Pf Γ (Values.test pred x j) (2^224) := by
  rw [rowEq] at h
  have b : price (andF (ringAt i) (andF (number i) (prefixAt (fun _ => x) i))) ≤ AddSeed.K :=
    fit (by rw [depth_and,ringDepth,depth_and,DecoderLookup.numberDepth,prefixDepth]; decide)
  have ni := (h.right b).left (fit (by rw [depth_and,DecoderLookup.numberDepth,prefixDepth]; decide))
  have nj := AddAdvance.isSuccNumber A.facts.data.basis.env (pad ni (by decide)) s
  let r := ringAt i
  have k := Force.addContext Γ r
  have I : Unpair.Interchange.Ind Γ := A.closed (Values.sep (Unpair.Interchange.point 1 0))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have g := Ring.advance (A.facts.map k) (closedMap k I) (extra r s)
    (pad (extra r ni) (by decide)) (get List.mem_cons_self)
  exact emit x nj (pad ((g.close (by decide)).inlineProof (h.left b)) (by decide))

theorem cases (A : Base Γ) (x : Fin n) : Values.Cases Γ pred x (2^224) := by
  refine ⟨predSmall,?_,?_⟩
  · intro m Δ f k i e
    have F := (A.map k).facts
    have h := (Ring.start F e).close (by decide)
    exact emit _ (pad (Commutative.emptyNumber F.data.basis.env e) (by decide)) (pad h (by decide))
  intro m Δ f k i j s h
  exact bridge (A.map k) s h

theorem testAt (A : Base Γ) (x : Fin n) (t : Pf Γ (number y) 512) :
    Pf Γ (Values.test pred x y) (2^224+696) := by
  let p := AddAdvance.induct (0 : Fin (n+1))
  let q := Values.law pred (1 : Fin (n+2)) 0 x.succ.succ
  let Θ := p :: Γ.map (rename Fin.succ)
  let Ξ := q :: Θ.map (rename Fin.succ)
  have i := bind Γ p
  have j := Force.comp i (bind Θ q)
  have l : Pf Θ p 0 := get List.mem_cons_self
  have v := separate (A.map i) 0 x.succ
  have c : DecoderArithmetic.Values.Cut Ξ pred 1 0 x.succ.succ (2^224) :=
    DecoderArithmetic.Values.Cut.mk (get List.mem_cons_self) (AddSeed.raise q l) ((cases A x).map j)
  have g : Pf Ξ (rename Fin.succ (Values.test pred x.succ y.succ)) (2^224+600) := by
    rw [Values.renameTest]
    exact DecoderArithmetic.Values.Cut.finish (y:=y.succ.succ) c (carry j t)
  have sm := predSmall
  have f := Deriv.exE (p:=q) (q:=Values.test pred x.succ y.succ) v g
    (room ((Values.subsetSize sm 0 x.succ).trans (by decide)))
    (room (by rw [Values.test,depth_rename]; omega))
  have w : Pf Θ (rename Fin.succ (Values.test pred x y)) (max 10 (2^224+600)+48) := by
    rw [Values.renameTest]
    exact f
  have r : Pf Γ (ex p) 0 := get (A.closed _ List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=Values.test pred x y) r w
    (of_decide_eq_true rfl) (room (by rw [Values.test,depth_rename]; omega))) (by decide)

theorem ring (A : Base Γ) (t : Pf Γ (number i) 512) : Pf Γ (ringAt i) (2^225) := by
  have h := testAt A i t
  have s : depth (Values.test pred i i) ≤ 1000 := by rw [Values.test,depth_rename]; exact predSmall
  rw [rowEq] at s h
  exact pad (h.left (fit (s.trans (by decide)))) (by decide)

theorem rotate (A : Base Γ) (h : Pf Γ (prodF a x v) 0)
    (g : Pf Γ (prodF b v w) 0) (k : Pf Γ (prodF b x r) 24) :
    Pf Γ (prodF a r w) (2^227) := by
  let p := rename (fun _ => b) mpAssoc
  let q := rename (fun _ => a) mpDist
  let t := prodF x b r
  let s := prodF v b w
  have c : Pf Γ p (2^225+24) :=
    (ring A (Ring.input g)).left (show price (ringAt b) ≤ AddSeed.K by rw [price,ringDepth]; decide)
  have d : Pf Γ q (2^225+24) :=
    (ring A (Ring.input h)).right (show price (ringAt a) ≤ AddSeed.K by rw [price,ringDepth]; decide)
  have e := A.facts.mulAt (pad k (by decide))
  have f := A.facts.mulAt (pad g (by decide))
  have y : Pf (s :: t :: q :: p :: Γ) (prodF a r w) 38 :=
    Ring.assocApply (x:=a) (y:=x) (u:=v) (i:=b)
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
      (extra s (extra t (extra q (extra p h))))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := ((y.inlineProof (extra t (extra q (extra p f)))).inlineProof
    (extra q (extra p e))).inlineProof (extra p d)
  exact pad (z.inlineProof c) (by decide)

open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

def modulus (a M b : Fin n) :=
  (Definable.Term.succ (.mul (.var 1) (.succ (Definable.addr 0)))).compile (two a M) b

theorem modulusMap (f : Fin n → Fin m) (a M b : Fin n) :
    rename f (modulus a M b) = modulus (f a) (f M) (f b) := by
  rw [modulus,Children.renameTerm,SetArithmetic.two_map,modulus]

def body (x a M z : Fin (n+3)) :=
  andF (modulus a M 1) (andF (.eq 0 x) (prodF 1 0 z))

def row (x a M v : Fin (n+1)) := andF
  (ex (ex (body x.succ.succ a.succ.succ M.succ.succ 2))) (.eq 0 v)

theorem shape (x a M v : Fin n) :
    DecoderArithmetic.Path.product x a M v = ex (row x.succ a.succ M.succ v.succ) := rfl

theorem prodSize (x a M v : Fin n) : depth (DecoderArithmetic.Path.product x a M v) ≤ 1000 := by
  have s := depth_rename (Decoder.four x a M v) (DecoderArithmetic.Path.product (0 : Fin 4) 1 2 3)
  rw [prodMap] at s
  exact s.le.trans (by decide +kernel)

theorem divSize (a M v : Fin n) : depth (DecoderArithmetic.Path.divides a M v) ≤ 1200 := by
  have h := prodSize (0 : Fin (n+1)) a.succ M.succ v.succ
  rw [DecoderArithmetic.Path.divides,depth_ex,DecoderArithmetic.Path.factor,depth_and,DecoderLookup.numberDepth]
  omega

theorem divMap (f : Fin n → Fin m) (a M v : Fin n) :
    rename f (DecoderArithmetic.Path.divides a M v) = DecoderArithmetic.Path.divides (f a) (f M) (f v) := by
  simp only [DecoderArithmetic.Path.divides,Line.rename_ex,DecoderArithmetic.Path.factor,Line.rename_and,Line.rename_number,prodMap]
  rfl

theorem finish (A : Base Γ) (ha : Pf Γ (modulus a M u) 0) (nr : Pf Γ (number r) 24)
    (h : Pf Γ (prodF u r w) (2^227)) : Pf Γ (DecoderArithmetic.Path.divides a M w) (2^227+160) := by
  have E := A.facts.data.basis.env
  have y : Build Γ (DecoderArithmetic.Path.product r a M w) AddSeed.K (2^227+108) := by
    rw [shape]
    apply Build.one (d:=2^227+96) w
    rw [row,Line.rename_and,rename]
    refine Build.and (d:=2^227+72) (e:=2) ?_ (done (E.refl w))
    rw [Line.rename_ex,Line.rename_ex]
    apply Build.two (d:=2^227+48) u r
    rw [Line.rename_comp,body,Line.rename_and,Line.rename_and,modulusMap,rename,Line.rename_prod]
    exact (done ha).and ((done (E.refl r)).and (done h))
  have z : Build Γ (DecoderArithmetic.Path.divides a M w) AddSeed.K (2^227+144) := by
    apply Build.one (d:=2^227+132) r
    rw [DecoderArithmetic.Path.factor,Line.rename_and,Line.rename_number,prodMap]
    exact (done nr).and y
  exact pad (z (fit ((divSize a M w).trans (by decide)))) (by decide)

theorem transfer (A : Base Γ) (ha : Pf Γ (modulus a M u) 0)
    (h : Pf Γ (prodF u x v) 0) (g : Pf Γ (prodF b v w) 0)
    (nx : Pf Γ (number x) 512) : Pf Γ (DecoderArithmetic.Path.divides a M w) (2^228) := by
  have z := A.facts.data.mulAt (Ring.input g) nx
  refine pad (Values.pick (p:=DecoderArithmetic.Path.divides a M w) (e:=2^227+160) Values.mulSize z
    ((divSize a M w).trans (by decide)) ?_) (by decide)
  intro m Δ f k r nr t
  rw [divMap]
  have ha' := carry k ha
  rw [modulusMap] at ha'
  have w := rotate (A.map k) (Unpair.prodMap k h) (Unpair.prodMap k g) t
  exact finish (A.map k) ha' nr w

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end
/-! Open the two product graphs and the quotient once each. The
modulus graph at the old marked address can be reused unchanged. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i x y z t l r M v w : Fin n}

open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private DecoderArithmetic.Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Source.Forcing.Arithmetic (prodF)
open _root_.Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure (modulus modulusMap prodSize divSize divMap)
variable {u c : Fin n}

theorem moveMul (E : Order.EqEnv Γ) (rx : Pf Γ (.eq r x) 48) (zv : Pf Γ (.eq z v) 24)
    (h : Pf Γ (prodF u r z) 48) : Pf Γ (prodF u x v) 2000 := by
  have g : Order.AtRank.Agree Strong.K Γ (three u r z) (three u x v) 53 := by
    have b := Order.AtRank.refl (k:=Strong.K) (by decide) E u
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad b (by decide),pad b (by decide)⟩
    · exact ⟨pad rx (by decide),Order.AtRank.symm (by decide) E rx⟩
    · exact ⟨pad zv (by decide),pad (Order.AtRank.symm (by decide) E zv) (by decide)⟩
  have s := Order.AtRank.congr E (prodF 0 1 2)
    (by rw [DecoderArithmetic.Unpair.prodDepth]; decide) _ _ g (by decide)
  rw [Line.rename_prod,Line.rename_prod,DecoderArithmetic.Unpair.prodDepth] at s
  exact pad (ap s h) (by decide)

private theorem unpack {s : HF.Formula (n+1)} {t : HF.Formula (n+3)}
    (h : Pf Γ (ex (andF (ex (ex t)) s)) d)
    (z : depth (ex (andF (ex (ex t)) s)) ≤ 4000)
    (small : depth p ≤ 2000)
    (child : ∀ {Δ : List (HF.Formula (n+3))},
      Force.extend (Prepared.shiftSlots (n+1) 2 ∘ Fin.succ) Γ Δ →
      Pf Δ (rename (Prepared.shiftSlots (n+1) 2) s) 24 → Pf Δ t 0 →
      price t ≤ Strong.K → Pf Δ (rename (Prepared.shiftSlots (n+1) 2 ∘ Fin.succ) p) e) :
    Pf Γ p (max d (max 24 (e+96)+3)+48) := by
  let r := andF (ex (ex t)) s
  let H := r :: Γ.map (rename Fin.succ)
  let f := Prepared.shiftSlots (n+1) 2
  let L := t :: H.map (rename f)
  have l := z
  rw [depth_ex] at l
  have g : Pf H r 0 := get List.mem_cons_self
  have k : Force.extend f H L := fun _ i => .tail _ (List.mem_map_of_mem i)
  have b : depth (ex (ex t)) ≤ 4000 := by rw [depth_and] at l; omega
  have c : price t ≤ Strong.K := by rw [depth_ex,depth_ex] at b; exact fit (by omega)
  refine h.exE (p:=r) (q:=p) (e:=max 24 (e+96)+3) ?_ (room z) (room (small.trans (by decide)))
  refine Prepared.openBlock (n:=n+1) (m:=2) (u:=t) (v:=rename Fin.succ p)
    (g.left (fit (by omega))) ?_ (room b) (room (by rw [depth_rename]; omega))
  rw [Line.rename_comp]
  exact child (Force.comp (bind Γ r) k) (carry k (g.right (fit (by omega)))) (get List.mem_cons_self) c

theorem openMul (A : Base Γ) (h : Pf Γ (DecoderArithmetic.Path.product x a M v) d)
    (small : depth p ≤ 2000)
    (child : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {u : Fin m}, Pf Δ (modulus (f a) (f M) u) 24 → Pf Δ (prodF u (f x) (f v)) 2000 →
        Pf Δ (rename f p) e) :
    Pf Γ p (max d (max 24 (e+96)+3)+48) := by
  have z := prodSize x a M v
  rw [Pure.shape,Pure.row] at z h
  refine unpack h (z.trans (by decide)) small ?_
  intro Δ k eq ht sm
  rw [rename] at eq
  have d' : price (andF (HF.Formula.eq 0 x.succ.succ.succ) (prodF 1 0 2)) ≤ Strong.K :=
    fit (by rw [depth_and,depth,DecoderArithmetic.Unpair.prodDepth]; decide)
  have prod := moveMul (A.map k).eq ((ht.right sm).left d') eq ((ht.right sm).right d')
  exact child k (u:=1) (ht.left sm) prod

theorem mapProduct (k : Force.extend f Γ Δ) (g : Pf Γ (DecoderArithmetic.Path.product x a M v) d) :
    Pf Δ (DecoderArithmetic.Path.product (f x) (f a) (f M) (f v)) d := by
  have h := carry k g
  rw [prodMap] at h
  exact h

theorem transfer (A : Base Γ) (ha : Pf Γ (modulus a M u) 24)
    (h : Pf Γ (prodF u x v) 2000) (g : Pf Γ (prodF b v w) 2000)
    (nx : Pf Γ (number x) 512) : Pf Γ (DecoderArithmetic.Path.divides a M w) (2^229) := by
  let s := modulus a M u
  let t := prodF u x v
  let c := prodF b v w
  let z := number x
  have k := Force.comp (Force.addContext Γ s) (Force.comp (Force.addContext (s :: Γ) t)
    (Force.comp (Force.addContext (t :: s :: Γ) c) (Force.addContext (c :: t :: s :: Γ) z)))
  have m := Pure.transfer (a:=a) (M:=M) (u:=u) (x:=x) (v:=v) (b:=b) (w:=w) (A.map k)
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have f := m.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have ret := ((f.inlineProof (extra c (extra t (extra s nx)))).inlineProof (extra t (extra s g))).inlineProof
    (extra s h)
  exact pad (ret.inlineProof ha) (by decide)

theorem factorTransfer (A : Base Γ) (h : Pf Γ (DecoderArithmetic.Path.product x a M v) 24)
    (g : Pf Γ (DecoderArithmetic.Path.product v y M w) 48) (nx : Pf Γ (number x) 512) :
    Pf Γ (DecoderArithmetic.Path.divides a M w) (2^230) := by
  refine pad (openMul (p:=DecoderArithmetic.Path.divides a M w) (e:=2^229+200) A h
    ((divSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f k u ha m₁
  rw [divMap]
  refine pad (openMul (p:=DecoderArithmetic.Path.divides (f a) (f M) (f w)) (e:=2^229) (A.map k)
    (mapProduct k g) ((divSize ..).trans (by decide)) ?_) (by decide)
  intro l Θ j i b _ m₂
  rw [divMap]
  have a' := carry i ha
  rw [modulusMap] at a'
  have h' := carry i m₁
  rw [Line.rename_prod] at h'
  have n' := num i (num k nx)
  exact transfer (A.map (Force.comp k i)) a' h' m₂ n'

theorem push : Push := by
  intro n Γ y M v w a S _ h
  let q := DecoderArithmetic.Path.factor a.succ M.succ v.succ
  have s := divSize a M v
  have b : price q ≤ Strong.K := by
    change depth (ex q) ≤ 1200 at s
    rw [depth_ex] at s
    exact fit (by omega)
  have z : Pf (q :: Γ.map (rename Fin.succ)) q 0 := get List.mem_cons_self
  have t := S.map (bind Γ q)
  refine pad (h.exE (p:=q) (q:=DecoderArithmetic.Path.divides a M w) (e:=2^230) ?_
    (room (s.trans (by decide))) (room ((divSize ..).trans (by decide)))) (by decide)
  rw [divMap]
  exact factorTransfer (x:=0) t.base (z.right b) t.mul (pad (z.left b) (by decide))

theorem byCancellation (G : Growth) (Q : Pull) : Extend := extend G push Q
end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
