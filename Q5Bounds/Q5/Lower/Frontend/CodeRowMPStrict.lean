import Q5Bounds.Q5.Lower.Frontend.CodeRowMPSplit
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativePair

/-! # Strict growth in the second coordinate when the first is nonempty

For z = y²+x, y ≤ y² and the last summand has a member.
For z = (x²+x)+y the intermediate sum has x² as a member.
Commute the last two summands and apply the same positive sum rule.
A member of the positive summand is enough to rule out zero, so
there is no need for a numerical guard on that particular member.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Strict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed
open DecoderArithmetic
open Commutative (Facts)
open Unpair (plusMap splitAt before)
open Values (bind carry num room fit)
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t u h k v l r : Fin n}

theorem positive (F : Facts Γ) (hx : Pf Γ (.mem i x) d) (g : Pf Γ (plus y x z) 48) :
    Pf Γ (.mem y z) (max d (2^220)+48) := by
  have h := Commutative.decompose F.data F.compare F.left F.addInd F.ind (Difference.guards g).2
  let p := empty x
  let q := Commutative.pred x
  have w : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have no : Pf (p :: Γ) (.imp (.mem i x) .bot) 2 :=
    (w.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have bad : Pf (p :: Γ) (.mem y z) (max 2 d+11) :=
    (extra ((HF.Formula.mem y z).imp .bot) (ap no (extra p hx))).impI.classical.enlarge
      (of_decide_eq_true rfl) le_rfl
  let a := andF (number 0) (successor 0 x.succ)
  have f := Force.comp (Force.addContext Γ q) (bind _ a)
  have t : Pf (a :: (q :: Γ).map (rename Fin.succ)) a 0 := get List.mem_cons_self
  have B := F.map f
  have b := Difference.reverse (i:=0) B.data B.compare B.difference
    (pad (t.left (of_decide_eq_true rfl)) (by decide))
    (pad (t.right (of_decide_eq_true rfl)) (by decide)) (plusMap f g)
  have u : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have yes := u.exE (p:=a) (q:=.mem y z) b (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (splitAt h bad yes (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem weakStrict (F : Facts Γ) (ny : Pf Γ (number y) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (before x y) d) (r : Pf Γ (.mem y z) e) :
    Pf Γ (.mem x z) (e+(max d 65536 + 24)) := by
  let p := HF.Formula.mem y z
  let q := HF.Formula.mem x y
  let t := HF.Formula.eq x y
  have k := Force.comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q)
  have B := F.map k
  have a := Difference.trans (x:=x) B.data B.difference (extra q (extra p ny))
    (extra q (extra p nz)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have E := (F.data.basis.env.push p).push t
  have b : Pf (t :: p :: Γ) t 0 := get List.mem_cons_self
  have c := ap (E.mem (E.symm b) (E.refl z)) (get (d:=0) (.tail _ List.mem_cons_self))
  exact (splitAt (extra p l) a c (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).inlineProof r

theorem strictWeak (F : Facts Γ) (ny : Pf Γ (number y) 512) (nz : Pf Γ (number z) 512)
    (l : Pf Γ (.mem x y) e) (r : Pf Γ (before y z) d) :
    Pf Γ (.mem x z) (e+(max d 65536 + 24)) := by
  let p := HF.Formula.mem x y
  let q := HF.Formula.mem y z
  let t := HF.Formula.eq y z
  have k := Force.comp (Force.addContext Γ p) (Force.addContext (p :: Γ) q)
  have B := F.map k
  have a := Difference.trans (x:=x) B.data B.difference (extra q (extra p ny))
    (extra q (extra p nz)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have E := (F.data.basis.env.push p).push t
  have b : Pf (t :: p :: Γ) t 0 := get List.mem_cons_self
  have c := ap (E.mem (E.refl x) b) (get (d:=0) (.tail _ List.mem_cons_self))
  exact (splitAt (extra p r) a c (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)).inlineProof l

private theorem lower (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (hx : Pf Γ (.mem i x) 512) (h : Pf Γ (Unpair.lower x y z) 0) :
    Pf Γ (.mem y z) (2^222) := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (Unpair.lower x y z) ≤ AddSeed.K := by rw [price,Unpair.lowerDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := bind Γ p
  have B := F.map k
  have w := fit (d.trans (by decide))
  have m : Pf _ (prodF y.succ y.succ 0) 24 := a.left w
  have s : Pf _ (plus 0 x.succ z.succ) 48 := pad (a.right w) (by decide)
  have l := Commutative.square B.data B.compare B.left B.addInd B.ind B.difference
    (num k ny) (pad m (by decide))
  have t := positive B (i:=i.succ) (carry k hx) s
  have v := weakStrict B (Commutative.mulNumber m) (pad (Unpair.plusNumber s) (by decide)) l t
  exact pad ((h.right r).exE (p:=p) (q:=.mem y z) v
    (room (by rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by decide)

private theorem upperEnd (F : Facts Γ) (hx : Pf Γ (.mem i x) 512)
    (p : Pf Γ (plus t x u) 48) (q : Pf Γ (plus u y z) 48) :
    Pf Γ (.mem y z) (2^221) := by
  have a := positive F hx p
  let b := plus y u z
  have k := Force.addContext Γ b
  have c := positive (x:=u) (i:=t) (y:=y) (z:=z) (F.map k) (extra b a)
    (get List.mem_cons_self)
  exact pad (c.inlineProof (Ring.commute F q)) (by decide)

private theorem upper (F : Facts Γ) (hx : Pf Γ (.mem i x) 512)
    (h : Pf Γ (Unpair.upper x y z) 0) : Pf Γ (.mem y z) (2^222) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (Unpair.twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have v := upperEnd (t:=1) (u:=0) (x:=x.succ.succ) (i:=i.succ.succ)
    (y:=y.succ.succ) (z:=z.succ.succ) (F.map k) (carry k hx)
    ((a.right rp).left rq) ((a.right rp).right rq)
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have l := b.exE (q:=.mem y.succ z.succ) v
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=.mem y z) l
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

theorem pair (F : Facts Γ) (ny : Pf Γ (number y) 512)
    (hx : Pf Γ (.mem i x) 512) (g : Pf Γ (pairF x y z) 48) : Pf Γ (.mem y z) (2^223) := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have a := lower (x:=x) (z:=z) (F.map (Force.addContext Γ l)) (extra l ny) (extra l hx)
    (get List.mem_cons_self)
  have b := upper (x:=x) (y:=y) (z:=z) (F.map (Force.addContext Γ u)) (extra u hx)
    (get List.mem_cons_self)
  have h : Pf Γ (orF l u) 48 := g
  exact pad (splitAt h a b (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)
    (of_decide_eq_true rfl)) (by decide)

/-- Each branch of the graph provides its second numerical guard. -/
theorem rightGuard (g : Pf Γ (pairF x y z) 48) : Pf Γ (number y) 2048 := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have h : Pf Γ (orF l u) 48 := g
  have low : Pf (l :: Γ) (number y) 1024 := by
    let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
    have a : Pf (p :: (l :: Γ).map (rename Fin.succ)) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have b := a.left (fit (d.trans (by decide)))
    have t : Pf _ (MulAdvance.product y.succ y.succ 0) 24 := b
    have v : Pf _ (number y.succ) 48 := t.left (show price (MulAdvance.product y.succ y.succ 0) ≤ AddSeed.K by rw [price,MulAdvance.productDepth]; decide)
    have r : Pf (l :: Γ) l 0 := get List.mem_cons_self
    exact pad ((r.right (show price l ≤ AddSeed.K by unfold l; rw [price,Unpair.lowerDepth]; decide)).exE (p:=p) (q:=number y) v
      (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  have high : Pf (u :: Γ) (number y) 1024 := by
    let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
    let p := andF (prodF x.succ.succ x.succ.succ 1) q
    have a : Pf (Unpair.twoOpen (u :: Γ) p) p 0 := get List.mem_cons_self
    have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
    have dq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
    have w := (a.right (fit (d.trans (by decide)))).right dq
    have v := (Difference.guards (x:=0) (i:=y.succ.succ) (y:=z.succ.succ) w).2
    have b : Pf (ex p :: (u :: Γ).map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
    have c := b.exE (q:=number y.succ) v (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
    have r : Pf (u :: Γ) u 0 := get List.mem_cons_self
    exact pad ((r.right (show price u ≤ AddSeed.K by unfold u; rw [price,Unpair.upperDepth]; decide)).exE (p:=ex p) (q:=number y) c
      (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)
  exact pad (splitAt h low high (by rw [Unpair.lowerDepth];decide)
    (by rw [Unpair.upperDepth];decide) (of_decide_eq_true rfl)) (by decide)

/-- The two pair graphs and a member of the tag witness suffice.
Only the strict comparison is transferred back to the original slots. -/
theorem fromGraphs (F : Facts Γ) (nt : Pf Γ (number t) 0)
    (e : Pf Γ (.eq z t) 24) (eq : Pf Γ (.eq y v) 48)
    (tag : Pf Γ (.mem i x) 512)
    (a : Pf Γ (pairF x y b) 48) (c : Pf Γ (pairF h b z) 48) :
    Pf Γ (.mem v t) (2^225) := by
  let ny := number y
  let nb := number b
  let nz := number z
  have nz' : Pf Γ nz 512 := by
    have E := F.data.basis.env
    have g : AddAdvance.Agree Γ (fun _ : Fin 1 => t) (fun _ => z) 32 :=
      fun _ => ⟨pad (E.symm e) (by decide),pad e (by decide)⟩
    have s := AddAdvance.congrFull E (number 0) (by decide +kernel) _ _ g (by decide)
    exact pad (ap s nt) (by decide +kernel)
  have k := Force.comp (Force.addContext Γ ny) (Force.addContext (ny :: Γ) nb)
  have B := F.map k
  have nb' : Pf (nb :: ny :: Γ) (number b) 512 := get List.mem_cons_self
  have l := pair B (get (.tail _ List.mem_cons_self)) (extra nb (extra ny tag)) (extra nb (extra ny a))
  have r := (Commutative.pair B nb' (extra nb (extra ny c))).2
  have m := strictWeak B nb' (extra nb (extra ny nz')) l r
  have t' := (m.inlineProof (extra ny (rightGuard c))).inlineProof (rightGuard a)
  exact pad (ap (F.data.basis.env.mem eq e) t') (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Strict
end
