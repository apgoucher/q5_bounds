import Q5Bounds.Q5.Lower.Frontend.CodeRowMPAgreement

/-! # Inversion of the implication step from numerical parser laws -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderLookup (entryDepth orDepth)
open private Decoder.test from Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic
variable {y : Fin n}

structure Key (Γ : List (HF.Formula n)) (U D c b a : Fin n) : Prop where
  ctx : Context Γ U
  top : Pf Γ (number c) 512
  left : Pf Γ (number b) 512
  right : Pf Γ (number a) 512
  parse : Pf Γ (readImp D c b a) 96

theorem Key.map (v : Key Γ U D c b a) (k : Force.extend f Γ Δ) :
    Key Δ (f U) (f D) (f c) (f b) (f a) := by
  have w := carry k v.parse
  rw [readImp,Line.rename_comp,Decoder.four_map] at w
  exact ⟨v.ctx.map k,numMap k v.top,numMap k v.left,numMap k v.right,w⟩

theorem Key.fresh (v : Key Γ U D c b a) :
    Key (Γ.map (rename Fin.succ)) U.succ D.succ c.succ b.succ a.succ :=
  v.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

/-- Only parsing tests occur here. There are no history or valuation arguments. -/
structure Tags : Prop where
  atom : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a : Fin n},
    Key Γ U D c b a → Pf Γ (rename (two D c) decoder.atomic) 72 → Pf Γ .bot (2^225)
  unary : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a x : Fin n} {k : Nat},
    Key Γ U D c b a → k ∈ [4,9,10] →
    Pf Γ (rename (three D c x) (unaryF k)) 72 → Pf Γ .bot (2^225)
  binary : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a x y : Fin n} {k : Nat},
    Key Γ U D c b a → k ∈ [5,6,8] →
    Pf Γ (rename (Decoder.four D c x y) (binaryF k)) 72 → Pf Γ .bot (2^225)
  unique : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a x y : Fin n},
    Key Γ U D c b a → Pf Γ (readImp D c x y) 72 →
    Pf Γ (.eq x b) (2^225) ∧ Pf Γ (.eq y a) (2^225)

def bundle (g s c b a : Fin n) :=
  andF (.mem b c) (andF (.mem a c) ((entry g b s).imp (entry g a s)))

theorem bundleDepth (g s c b a : Fin n) : depth (bundle g s c b a) = 31 := by
  simp only [bundle,depth_and,depth,entryDepth]
  decide

theorem bundleMap (f : Fin n → Fin m) (g s c b a : Fin n) :
    rename f (bundle g s c b a) = bundle (f g) (f s) (f c) (f b) (f a) := by
  simp only [bundle,Line.rename_and,rename,Order.renameEntry]

private theorem equalAt (v : Key Γ U D c b a)
    (l : Pf Γ (.eq x b) (2^225)) (r : Pf Γ (.eq y a) (2^225))
    (h : Pf Γ (bundle g s c x y) 128) :
    Pf Γ (bundle g s c b a) (2^225+512) := by
  have t := v.ctx.env
  let m := Q5Bounds.Choice.SetForcing.Atomic.five g s c x y
  let j := Q5Bounds.Choice.SetForcing.Atomic.five g s c b a
  have idt (w : Fin n) : Pf Γ (.eq w w) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) t w) (by decide)
  have d : Order.AtRank.Agree K Γ m j (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))
    · exact ⟨idt g,idt g⟩
    · exact ⟨idt s,idt s⟩
    · exact ⟨idt c,idt c⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) t l⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) t r⟩
  have z := Order.AtRank.congr t (bundle 0 1 2 3 4)
    (by rw [bundleDepth]; decide) _ _ d (by decide)
  rw [bundleMap,bundleMap,bundleDepth] at z
  exact pad (ap z h) (by decide)

namespace Move

theorem split (l : Move Γ p r d) (u : Move Γ q r e) :
    Move Γ (orF p q) r (max d e+24) := by
  intro a b
  rw [orDepth] at a
  let w := r.imp .bot
  let Θ := w :: orF p q :: Γ
  have no : Pf Θ w 0 := get List.mem_cons_self
  have first : Pf Θ (p.imp r) d := extra _ (extra _ (l (by omega) b))
  have last : Pf Θ (q.imp r) e := extra _ (extra _ (u (by omega) b))
  have pre := ap (extra p first) (get (d:=0) List.mem_cons_self)
  have neg := Recognize.close (by omega) (of_decide_eq_true rfl) (ap (extra p no) pre)
  have hit : Pf Θ ((p.imp .bot).imp q) 0 := get (.tail _ List.mem_cons_self)
  have bad := ap no (ap last (ap hit neg))
  apply bad.impI.classical.impI.enlarge
  · simp only [price,depth,orDepth,w,Strong.K]
    omega
  · omega

theorem eliminate {x : HF.Formula (n+1)}
    (c : Move (Γ.map (rename Fin.succ)) x (rename Fin.succ q) d) :
    Move Γ (ex x) q (d+54) := by
  intro l r
  have h : Pf (ex x :: Γ) (ex x) 0 := get List.mem_cons_self
  have m := c (by rw [depth_ex] at l; omega) (by rw [depth_rename]; exact r)
  have k := ap (extra x (extra (rename Fin.succ (ex x)) m)) (get (d:=0) List.mem_cons_self)
  exact pad (Recognize.close l r (h.exE k (room (by omega)) (room (by omega)))) (by omega)

theorem reject (z : Pf (p :: Γ) .bot (2^225)) (a : depth p ≤ 2000)
    (b : depth q ≤ 2000) : Pf Γ (.imp p q) (2^225+12) := by
  have t := (extra (q.imp .bot) z).impI.classical
  apply t.impI.enlarge
  · simp only [price,depth,Strong.K]; omega
  · decide

end Move

private theorem parts (t : Pf Γ (andF p q) d) (h : depth (andF p q) ≤ 2000) :
    Pf Γ p (d+24) ∧ Pf Γ q (d+24) ∧ depth p ≤ 2000 ∧ depth q ≤ 2000 := by
  have z := fit (h.trans (by decide : 2000 ≤ 4000))
  exact ⟨t.left z,t.right z,by rw [depth_and] at h; omega,by rw [depth_and] at h; omega⟩

private theorem atomCase (T : Tags) (v : Key Γ U D c b a) {z : HF.Formula n} :
    Move Γ (andF (rename (two D c) decoder.atomic) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  have t := (parts (get (Γ:=andF (rename (two D c) decoder.atomic) z :: Γ) (d:=0) List.mem_cons_self) i).1
  exact T.atom (v.map (Force.addContext _ _)) (pad t (by decide))

private theorem oneCase (T : Tags) (v : Key Γ U D c b a) {k : Nat} (w : k ∈ [4,9,10])
    {x : Fin n} {z : HF.Formula n} :
    Move Γ (andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z) q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (andF (.mem x c) (rename (three D c x) (unaryF k))) z
  obtain ⟨t,_,h,_⟩ := parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  exact T.unary (x:=x) (v.map (Force.addContext _ _)) w (pad (parts t h).2.1 (by decide))

def testPair (c x y : Fin n) (p : HF.Formula n) :=
  andF (.mem x c) (andF (.mem y c) p)

private theorem pairCase (T : Tags) (v : Key Γ U D c b a) {k : Nat} (w : k ∈ [5,6,8])
    {x y : Fin n} {z : HF.Formula n} :
    Move Γ (andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z)
      q (2^225+12) := by
  intro i j
  apply Move.reject _ i j
  let u := andF (testPair c x y (rename (Decoder.four D c x y) (binaryF k))) z
  obtain ⟨t,_,h,_⟩ := parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨_,p,_,h⟩ := parts t h
  exact T.binary (x:=x) (y:=y) (v.map (Force.addContext _ _)) w (parts p h).2.1

private theorem matched (T : Tags) (v : Key Γ U D c b a) {x y : Fin n} :
    Move Γ (andF (testPair c x y (readImp D c x y)) ((entry g x s).imp (entry g y s)))
      (bundle g s c b a) (2^225+514) := by
  intro i j
  let u := andF (testPair c x y (readImp D c x y)) ((entry g x s).imp (entry g y s))
  obtain ⟨t,z,h,_⟩ := parts (get (Γ:=u::Γ) (d:=0) List.mem_cons_self) i
  obtain ⟨l,p,_,h⟩ := parts t h
  obtain ⟨r,k,_,_⟩ := parts p h
  have w := v.map (Force.addContext Γ u)
  obtain ⟨e,f⟩ := T.unique w k
  have n := r.andI z (fit (by simp only [depth_and,depth,entryDepth]; decide))
  have m := l.andI n (fit (by simp only [depth_and,depth,entryDepth]; decide))
  exact Recognize.close i j (equalAt w e f (pad m (by decide)))

private theorem select {t α β γ δ ε ζ η θ : HF.Formula n}
    (a : Move Γ α q (2^225+12)) (b : Move Γ β q (2^225+12+54))
    (c : Move Γ γ q (2^225+12+54+54)) (l : Move Γ δ q (2^225+12+54+54))
    (i : Move Γ ε q (2^225+514+54+54)) (f : Move Γ ζ q (2^225+12+54+54))
    (j : Move Γ η q (2^225+12+54)) (k : Move Γ θ q (2^225+12+54)) :
    Move Γ (andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))) q
      (2^226) := by
  intro u v
  have h := Move.split a (Move.split b (Move.split c (Move.split l (Move.split i
    (Move.split f (Move.split j k))))))
  rw [depth_and] at u
  have z := h (by omega) v
  let w := andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))
  have y : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have x := y.right (fit (by rw [depth_and]; omega))
  exact pad (Recognize.close (by rw [depth_and]; omega) v (ap (extra w z) x)) (by decide)

private theorem decode (T : Tags) (v : Key Γ U D c b a) (g s : Fin n) :
    Move Γ (step U D g c s) (bundle g s c b a) (2^226) := by
  rw [stepEq]
  unfold Decoder.test
  apply select
  · exact atomCase T v
  · exact Move.eliminate (oneCase T v.fresh (k:=4) (by decide))
  · exact Move.eliminate (Move.eliminate (pairCase T v.fresh.fresh (k:=5) (by decide)))
  · exact Move.eliminate (Move.eliminate (pairCase T v.fresh.fresh (k:=6) (by decide)))
  · apply Move.eliminate
    apply Move.eliminate
    rw [bundleMap,bundleMap]
    exact matched T v.fresh.fresh
  · exact Move.eliminate (Move.eliminate (pairCase T v.fresh.fresh (k:=8) (by decide)))
  · exact Move.eliminate (oneCase T v.fresh (k:=9) (by decide))
  · exact Move.eliminate (oneCase T v.fresh (k:=10) (by decide))

theorem Tags.invert (T : Tags) : Invert := by
  intro n Γ U D c b a g s A nc nb na t v
  have k : Key Γ U D c b a := ⟨A,nc,nb,na,t⟩
  have r := (bundleDepth g s c b a).le.trans (by decide : 31 ≤ 2000)
  have h := ap (decode T k g s ((stepDepth ..).le.trans (by decide)) r) v
  obtain ⟨l,q,_,e⟩ := parts h r
  obtain ⟨u,w,_,_⟩ := parts q e
  exact ⟨pad l (by decide),pad u (by decide),pad w (by decide)⟩

theorem numerical (p : Needed) (arith : Arithmetic) (t : Tags) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  mp p arith t.invert

end Q5Bounds.Frontend.SetProof.Row.MP
end
