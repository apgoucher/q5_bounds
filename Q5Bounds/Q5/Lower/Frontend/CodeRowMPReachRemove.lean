import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachStrip

/-! # Cancelling a product from an internal divisibility witness

For D = M·s + 1, the two multiples D·x and s·(M·x) differ by x. Thus
divisibility of M·x by D implies divisibility of x. Repeating this
argument removes (M·t) when a witness that t divides M is available.
No step requires the input multiple to be positive. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_and)
open AddSeed (Pf get extra pad)
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename)
variable {n m d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a b c D M x y z u v w r i s q t : Fin n}

private theorem rightNumber (p : Pf Γ (prodF x y z) 0) : Pf Γ (number y) 512 := by
  have h : Pf Γ (MulAdvance.product x y z) 0 := p
  have r := h.right (show price (MulAdvance.product x y z) ≤ AddSeed.K by
    rw [price,MulAdvance.productDepth]; decide)
  exact pad (r.left (by
    simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)) (by decide)

private theorem pivot (A : Base Γ) (p : Pf Γ (prodF a x v) d)
    (g : Pf Γ (prodF b v w) e) (k : Pf Γ (prodF b x r) h) :
    Pf Γ (prodF a r w) (d+(e+(h+2^227))) := by
  let P := prodF a x v
  let G := prodF b v w
  let K := prodF b x r
  have i := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) G)
    (Force.addContext (G :: P :: Γ) K))
  have z := rotate (a:=a) (x:=x) (v:=v) (b:=b) (r:=r) (w:=w) (A.map i)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact ((z.inlineProof (extra G (extra P k))).inlineProof (extra P g)).inlineProof p

/-- Reassociate the product (a · b) · x as a · (b · x). -/
private theorem groupFirst (A : Base Γ) (p : Pf Γ (prodF a b c) 0)
    (g : Pf Γ (prodF c x u) 24) (k : Pf Γ (prodF b x v) 24) :
    Pf Γ (prodF a v u) (2^228) :=
  pad (pivot A p (A.facts.mulAt (pad g (by decide)))
    (A.facts.mulAt (pad k (by decide)))) (by decide)

/-- Reassociate the same product as b · (a · x). -/
private theorem groupMiddle (A : Base Γ) (p : Pf Γ (prodF a b c) 0)
    (g : Pf Γ (prodF c x u) 24) (k : Pf Γ (prodF a x v) 24) :
    Pf Γ (prodF b v u) (2^228) :=
  pad (pivot A (A.facts.mulAt (pad p (by decide))) (A.facts.mulAt (pad g (by decide)))
    (A.facts.mulAt (pad k (by decide)))) (by decide)

theorem Div.scale (A : Base Γ) (p : Pf Γ (Div D x) 0) (g : Pf Γ (prodF q x y) 0) :
    Pf Γ (Div D y) (2^228) := by
  refine pad (divOpen (q:=Div D y) (e:=2^227+84) p
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f i u nu h
  rw [divRename]
  have a := A.map i
  have r := Unpair.prodMap i g
  have t := a.facts.data.mulAt (Ring.input r) (pad nu (by decide))
  refine Values.pick (p:=Div (f D) (f y)) (e:=2^227+36) Values.mulSize t
    ((divSizeSmall ..).trans (by decide)) ?_
  intro l Θ k j v nv k'
  rw [divRename]
  exact divIntro (pad nv (by decide)) (rotate (a.map j) (Unpair.prodMap j h) (Unpair.prodMap j r) k')

theorem divMapAt (k : Force.extend f Γ Δ) (h : Pf Γ (Div D x) d) :
    Pf Δ (Div (f D) (f x)) d := by
  have v := Values.carry k h
  rw [divRename] at v
  exact v

/-- A cut on divisibility charges the larger of the two heights. -/
private theorem divCut (h : Pf Γ (Div D x) d) (t : Pf (Div D x :: Γ) (Div a b) e) :
    Pf Γ (Div a b) (max (e+2) d+1) := by
  apply (h.cut t).enlarge _ le_rfl
  exact max_le (max_le le_rfl (Values.fit (by
    rw [depth]
    have m := divSizeSmall D x
    have n := divSizeSmall a b
    omega))) le_rfl

private theorem scaleByMiddle (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M x y) 0) (b : Pf Γ (prodF z x u) 24)
    (h : Pf Γ (Div D y) 0) : Pf Γ (Div D u) (2^229) := by
  let P := prodF s y u
  have k := Force.addContext Γ P
  have r := Div.scale (q:=s) (y:=u) (A.map k) (extra P h) (get List.mem_cons_self)
  exact r.inlineProof (groupMiddle A m.product b (pad p (by decide)))

private theorem dropSum (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF z x u) 24) (g : Pf Γ (plus u x w) 24)
    (h : Pf Γ (Div D u) (2^229)) (nx : Pf Γ (number x) 512) :
    Pf Γ (Div D x) (2^229+2^220) := by
  let P := plus u x w
  let Q := Div D u
  let R := Div D w
  have y := A.facts.left.atRow (pad m.last (by decide)) (pad p (by decide))
    (pad g (by decide))
  have right := divIntro nx y
  let k := Force.comp (Force.addContext Γ P) (Force.comp (Force.addContext (P :: Γ) Q)
    (Force.addContext (Q :: P :: Γ) R))
  have b := strip (o:=z) (D:=D) (x:=u) (y:=x) (z:=w) (A.map k)
    (extra R (extra Q (extra P m.last))) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have l := b.inlineProof (extra Q (extra P right))
  exact pad ((divCut (extra P h) l).inlineProof g) (by decide)

/-- Since D = M·s + 1, divisibility by D survives removal of M.
The left multiple D·x is the sum z·x + x. -/
theorem removeM (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M x y) 0) (h : Pf Γ (Div D y) 0) :
    Pf Γ (Div D x) (2^230) := by
  have nx := rightNumber p
  have nz := Commutative.mulNumber (pad m.product (by decide))
  have zx := A.facts.data.mulAt nz nx
  refine pad (Values.pick (p:=Div D x) (e:=2^229+2^220+48) Values.mulSize zx
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro l Δ f j u nu prod
  rw [divRename]
  have k := A.map j
  have left := scaleByMiddle (u:=u) k (m.map j) (Unpair.prodMap j p) prod (divMapAt j h)
  have s := k.facts.data.sum (pad nu (by decide)) (Values.num j nx)
  refine Values.pick (p:=Div (f D) (f x)) (e:=2^229+2^220) Values.addSize s
    ((divSizeSmall ..).trans (by decide)) ?_
  intro n Θ r i w _ add
  rw [divRename]
  have nn := Values.num (Force.comp j i) nx
  exact dropSum (w:=w) (k.map i) ((m.map j).map i) (Unpair.prodMap i prod) add
    (divMapAt i left) nn

private theorem descend (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M t y) 0) (r : Pf Γ (prodF y v w) 0)
    (h : Pf Γ (Div D w) 0) (k : Pf Γ (prodF t q M) 0)
    (tv : Pf Γ (prodF t v c) 24) (mv : Pf Γ (prodF M v b) 24) :
    Pf Γ (Div D v) (2^230 + 2^229) := by
  have f := groupFirst A p (pad r (by decide)) tv
  let P := prodF M c w
  let l := Force.addContext Γ P
  have v₁ := removeM (x:=c) (A.map l) (m.map l) (get List.mem_cons_self) (extra P h)
  have dc := v₁.inlineProof f
  have g := groupMiddle A k mv tv
  let H := Div D c
  let G := prodF q c b
  let j := Force.comp (Force.addContext Γ H) (Force.addContext (H :: Γ) G)
  have u := Div.scale (D:=D) (x:=c) (q:=q) (y:=b) (A.map j)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have db := divCut dc (u.inlineProof (extra H g))
  let B := Div D b
  let V := prodF M v b
  let i := Force.comp (Force.addContext Γ B) (Force.addContext (B :: Γ) V)
  have final := removeM (x:=v) (y:=b) (A.map i) (m.map i)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  exact pad (divCut db (final.inlineProof (extra B mv))) (by decide)

/-- From D dividing (M·t)·v and t dividing M, remove M, scale t·v
by the given quotient of M, and remove M once more. -/
theorem removeBoth (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (prodF M t y) 0) (r : Pf Γ (prodF y v w) 0)
    (q : Pf Γ (Div t M) 0) (h : Pf Γ (Div D w) 0) :
    Pf Γ (Div D v) (2^231) := by
  have ct := A.facts.data.mulAt (rightNumber p) (rightNumber r)
  refine pad (Values.pick (p:=Div D v) (e:=2^230+2^229+176) Values.mulSize ct
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro l Δ f j c _ tv
  rw [divRename]
  refine divOpen (q:=Div (f D) (f v)) (e:=2^230+2^229+48) (divMapAt j q)
    ((divSizeSmall ..).trans (by decide)) ?_
  intro l' Θ g a u _ k
  rw [divRename]
  let i := Force.comp j a
  have z := (A.map i).facts.data.mulAt (Values.num i (Ring.input p)) (Values.num i (rightNumber r))
  refine Values.pick (p:=Div (g (f D)) (g (f v))) (e:=2^230+2^229) Values.mulSize z
    ((divSizeSmall ..).trans (by decide)) ?_
  intro l'' Ξ b e x _ mv
  rw [divRename]
  let all := Force.comp i e
  have k' := Unpair.prodMap e k
  have h' := divMapAt all h
  have tv' := Unpair.prodMap (Force.comp a e) tv
  have goal := descend (b:=x) (c:=b (g c)) (A.map all) (m.map all)
    (Unpair.prodMap all p) (Unpair.prodMap all r) h' k' tv' mv
  exact goal

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
end

