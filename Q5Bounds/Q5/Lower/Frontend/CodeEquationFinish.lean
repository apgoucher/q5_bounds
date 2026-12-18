import Q5Bounds.Q5.Lower.Frontend.CodeEquationInstances
import Q5Bounds.Q5.Lower.Frontend.CodeEquationReverse
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

/-! # Decoding a member of the filtered union with a single entry added -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {L H k U W : Fin n}

abbrev limit := 2^228
abbrev room := 2^231

theorem openOne {b : HF.Formula (n+1)} {q : HF.Formula n}
    (h : Pf Γ (ex b) d) (c : depth (ex b) ≤ 256) (cq : depth q ≤ 256)
    (step : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ b 0 → Pf Ξ (rename Fin.succ q) e) : Pf Γ q (max d e + 48) :=
  h.exE (step liftBind (get List.mem_cons_self)) (Mem.cheap c (by decide))
    (Mem.cheap cq (by decide))

private theorem branch {a b q : HF.Formula n}
    (h : Pf Γ (orF a b) d) (l : Pf (a :: Γ) q e) (r : Pf (b :: Γ) q e)
    (ha : depth a ≤ 256) (hb : depth b ≤ 256) (hq : depth q ≤ 256) :
    Pf Γ q (max d e + 20) := by
  let Δ := q.imp .bot :: Γ
  have no : Pf (a :: Δ) (q.imp .bot) 0 := get (.tail _ List.mem_cons_self)
  have yes : Pf (a :: Δ) q e := by
    apply l.weaken
    intro u i
    rcases List.mem_cons.mp i with rfl | i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i)
  have bad := (ap no yes).impI
  have witness := (h.weaken (Θ:=Δ) fun _ i => .tail _ i).mp bad
  have answer := (r.impI.weaken (Θ:=Δ) fun _ i => .tail _ i).mp witness
  have fin : Pf Δ (q.imp .bot) 0 := get List.mem_cons_self
  apply (fin.mp answer).impI.classical.enlarge
  · simp only [price,depth,K]; omega
  · omega

/-- The successive witnesses are U, W and g. -/
def leaf (w : Site n) (g z : Fin n) := andF (good w g) (.mem z g)
def atGraph (w : Site n) (W z : Fin n) :=
  ex (andF (.mem 0 W.succ) (leaf (w.map Fin.succ) 0 z.succ))
def atRow (w : Site n) (U z : Fin n) :=
  ex (andF (.mem 0 U.succ) (atGraph (w.map Fin.succ) 0 z.succ))
def pool (w : Site n) (L z : Fin n) :=
  ex (andF (.mem 0 L.succ) (atRow (w.map Fin.succ) 0 z.succ))

def describe (w : Site n) (L H k z : Fin n) :=
  andF ((pool w L z).imp (.mem z H)) ((HF.Formula.mem z H).imp
    (orF (.eq z k) (pool w L z)))

def adjoined (w : Site n) (L H k : Fin n) :=
  andF (.mem k H) (.all (describe (w.map Fin.succ) L.succ H.succ k.succ 0))

theorem leafDepth (w : Site n) (g z : Fin n) : depth (leaf w g z) ≤ 69 := by
  have h := goodDepth w g
  simp only [leaf,depth_and,depth]; omega

theorem graphDepth (w : Site n) (W z : Fin n) : depth (atGraph w W z) ≤ 75 := by
  have h := leafDepth (w.map Fin.succ) 0 z.succ
  simp only [atGraph,depth_ex,depth_and,depth]; omega

theorem rowBound (w : Site n) (U z : Fin n) : depth (atRow w U z) ≤ 81 := by
  have h := graphDepth (w.map Fin.succ) 0 z.succ
  simp only [atRow,depth_ex,depth_and,depth]; omega

theorem poolDepth (w : Site n) (L z : Fin n) : depth (pool w L z) ≤ 87 := by
  have h := rowBound (w.map Fin.succ) 0 z.succ
  simp only [pool,depth_ex,depth_and,depth]; omega

open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
theorem descDepth (w : Site n) (L H k z : Fin n) : depth (describe w L H k z) ≤ 92 := by
  have h := poolDepth w L z
  simp only [describe,depth_and,orF,LaverWA0.VonNeumannArithmetic.neg,depth]; omega

theorem addDepth (w : Site n) (L H k : Fin n) : depth (adjoined w L H k) ≤ 96 := by
  have h := descDepth (w.map Fin.succ) L.succ H.succ k.succ 0
  simp only [adjoined,depth_and,depth]; omega

theorem atElement (t : Pf Γ (adjoined w L H k) 0) (z : Fin n) :
    Pf Γ (describe w L H k z) 26 := by
  have c := Mem.cap (addDepth w L H k) (by decide)
  apply ((t.right c).allE z).enlarge _ le_rfl
  simp only [adjoined,price,depth_and] at c
  unfold price; omega

theorem insert (t : Pf Γ (adjoined w L H k) 0)
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24) (c : Pf Γ (.mem g W) 24)
    (h : Pf Γ (good w g) 1024) (m : Pf Γ (.mem z g) 48) :
    Pf Γ (.mem z H) 1200 := by
  have p : Pf Γ (leaf w g z) 1048 := h.andI m (Mem.cap (leafDepth ..) (by decide))
  have q : Pf Γ (atGraph w W z) 1084 := by
    have small : price (andF (.mem g W) (leaf w g z)) ≤ K := by
      have r := leafDepth w g z
      simp only [price,depth_and,depth,K]; omega
    exact Deriv.exI g (c.andI p small) (Mem.cap (graphDepth ..) (by decide))
  have r : Pf Γ (atRow w U z) 1120 := by
    have small : price (andF (.mem W U) (atGraph w W z)) ≤ K := by
      have r := graphDepth w W z
      simp only [price,depth_and,depth,K]; omega
    exact Deriv.exI W (b.andI q small) (Mem.cap (rowBound ..) (by decide))
  have s : Pf Γ (pool w L z) 1156 := by
    have small : price (andF (.mem U L) (atRow w U z)) ≤ K := by
      have r := rowBound w U z
      simp only [price,depth_and,depth,K]; omega
    exact Deriv.exI U (a.andI r small) (Mem.cap (poolDepth ..) (by decide))
  exact pad (ap ((atElement t z).left (Mem.cap (descDepth ..) (by decide))) s) (by decide)

/-- Make a triple from a fixed code without appealing to extensionality. -/
theorem put {a : Fin n} (inner : Pf Γ (ordered x y a) 48) (outer : Pf Γ (ordered p a z) 48)
    (m : Pf Γ (.mem z H) 1200) : Pf Γ (tripleF H p x y) 1272 := by
  have e : Pf Γ (entry H p a) 1236 :=
    Deriv.exI z (outer.andI m (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact Deriv.exI a (inner.andI e (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem openTriple {a : HF.Formula n} (h : Pf Γ (tripleF g p x y) 1024)
    (r : depth a ≤ 256)
    (step : ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Ξ → ∀ b z, Pf Ξ (ordered (f x) (f y) b) 48 →
      Pf Ξ (ordered (f p) b z) 48 → Pf Ξ (.mem z (f g)) 48 → Pf Ξ (rename f a) d) :
    Pf Γ a (max 1024 d+96) := by
  refine pad (openOne (q:=a) (e:=max 1024 d+48) h (of_decide_eq_true rfl) r ?_) (by omega)
  intro Ξ i body
  have u := body.left (of_decide_eq_true rfl)
  have v := body.right (of_decide_eq_true rfl)
  refine pad (openOne (q:=rename Fin.succ a) (e:=d) v (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact r) ?_) (by omega)
  intro Θ j b
  rw [Line.rename_comp]
  exact step (Force.comp i j) 1 0 (pad (carry j u) (by decide))
    (pad (b.left (of_decide_eq_true rfl)) (by decide))
    (pad (b.right (of_decide_eq_true rfl)) (by decide))

theorem retain (t : Pf Γ (adjoined w L H k) 0) : Retain Γ w L H := by
  intro m Ξ f i U W g p x y a b c h old
  refine pad (openTriple (d:=1272) (a:=tripleF (f H) p x y) old (of_decide_eq_true rfl)
    ?_) (by decide)
  intro r Θ u j v z inner outer mem
  have t' : Pf Θ (adjoined (w.map (u ∘ f)) (u (f L)) (u (f H)) (u (f k))) 0 :=
    carry (Force.comp i j) t
  exact put (H:=u (f H)) (p:=u p) (x:=u x) (y:=u y) (a:=v) (z:=z) inner outer
    (insert (U:=u U) (W:=u W) (g:=u g) t' (carry j a) (carry j b) (carry j c)
      (carryGood j h) mem)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # The inherited and singleton cases for any bounded test of a triple -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {L H k : Fin n}

theorem openPool {a : HF.Formula n} (h : Pf Γ (pool w L z) 128) (r : depth a ≤ 256)
    (step : ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Ξ → ∀ U W g, Pf Ξ (.mem U (f L)) 24 →
      Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
      Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (.mem (f z) g) 48 → Pf Ξ (rename f a) d) :
    Pf Γ a (max 128 d+144) := by
  have pc := poolDepth w L z
  refine pad (openOne (q:=a) (e:=max 128 d+96) h (pc.trans (by decide)) r ?_) (by omega)
  intro Ξ i b
  have cb := Mem.cap (show depth (andF (.mem 0 L.succ)
    (atRow (w.map Fin.succ) 0 z.succ)) ≤ 87 by rw [pool,depth_ex] at pc; omega) (by decide)
  have u := b.left cb
  let w₁ := w.map Fin.succ
  have rc := rowBound w₁ 0 z.succ
  refine pad (openOne (q:=rename Fin.succ a) (e:=max 128 d+48) (b.right cb)
    (rc.trans (by decide)) (by rw [depth_rename]; exact r) ?_) (by omega)
  intro Θ j c
  have cc := Mem.cap (show depth (andF (.mem 0 (0 : Fin (n+1)).succ)
    (atGraph (w₁.map Fin.succ) 0 z.succ.succ)) ≤ 81 by rw [atRow,depth_ex] at rc; omega)
    (by decide)
  have t := c.left cc
  let w₂ := w₁.map Fin.succ
  have gc := graphDepth w₂ 0 z.succ.succ
  refine pad (openOne (q:=rename Fin.succ (rename Fin.succ a)) (e:=d) (c.right cc)
    (gc.trans (by decide)) (by rw [depth_rename,depth_rename]; exact r) ?_) (by omega)
  intro Λ l g
  have cg := Mem.cap (show depth (andF (.mem 0 (0 : Fin (n+2)).succ)
    (leaf (w₂.map Fin.succ) 0 z.succ.succ.succ)) ≤ 75 by
      rw [atGraph,depth_ex] at gc; omega) (by decide)
  have cd := Mem.cap (leafDepth (w₂.map Fin.succ) 0 z.succ.succ.succ) (by decide)
  rw [Line.rename_comp,Line.rename_comp]
  exact step (Force.comp i (Force.comp j l)) 2 1 0 (carry (Force.comp j l) u) (carry l t)
    (g.left cg) (pad ((g.right cg).left cd) (by decide)) ((g.right cg).right cd)

/-- A test respects two readings of equal codes. This is the one
congruence rule used to pass from the singleton to its three slots. -/
def Decode (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ {r : Nat} (Q : HF.Formula (r+3)) (τ : Fin r → Fin m),
    depth Q ≤ 100 → ∀ p x y j k t a b l z,
    Pf Δ (ordered x y j) 48 → Pf Δ (ordered p j k) 48 →
    Pf Δ (ordered a b l) 48 → Pf Δ (ordered t l z) 48 → Pf Δ (.eq z k) 0 →
    Pf Δ (test Q τ p x y) room → Pf Δ (test Q τ t a b) (room+2^229)

theorem Decode.map (h : Decode Γ) (i : Force.extend f Γ Δ) : Decode Δ :=
  fun j => h (Force.comp i j)

theorem renTest {r : Nat} (Q : HF.Formula (r+3)) (f : Fin r → Fin n)
    (u : Fin n → Fin m) (t a b : Fin n) :
    rename u (test Q f t a b) = test Q (u ∘ f) (u t) (u a) (u b) := by
  rw [test,Line.rename_comp,test]
  apply congrArg (fun v => rename v Q)
  refine funext (Fin.cases rfl ?_)
  exact Fin.cases rfl (Fin.cases rfl fun _ => rfl)

def Inherited (Γ : List (HF.Formula n)) (w : Site n) (L : Fin n)
    (Q : HF.Formula (n+3)) : Prop :=
  ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ U W g t a b,
    Pf Ξ (.mem U (f L)) 24 → Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
    Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (tripleF g t a b) 1024 →
    Pf Ξ (test Q f t a b) room

private theorem fromPool {Q : HF.Formula (n+3)}
    (small : depth Q ≤ 100) (h : Inherited Γ w L Q)
    (i : Force.extend f Γ Δ) {a b t l z : Fin m}
    (inner : Pf Δ (ordered a b l) 48) (outer : Pf Δ (ordered t l z) 48)
    (src : Pf Δ (pool (w.map f) (f L) z) 128) :
    Pf Δ (test Q f t a b) (room+144) := by
  have r : depth (test Q f t a b) ≤ 256 := by rw [test,depth_rename]; omega
  refine pad (openPool (d:=room) src r ?_) (by decide)
  intro j Ξ u m U W g a' b' c' ok mem
  have en : Pf Ξ (entry g (u t) (u l)) 84 :=
    Deriv.exI (u z) ((carry m outer).andI mem (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have gr : Pf Ξ (tripleF g (u t) (u a) (u b)) 120 :=
    Deriv.exI (u l) ((carry m inner).andI en (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  rw [renTest]
  exact h (Force.comp i m) U W g _ _ _ a' b' c' ok (pad gr (by decide))

variable {j : Fin n}
private theorem reason {Q : HF.Formula (n+3)}
    (dec : Decode Γ) (s : depth Q ≤ 100) (old : Inherited Γ w L Q)
    (inRoot : Pf Γ (ordered x y j) 48) (outRoot : Pf Γ (ordered p j k) 48)
    (adj : Pf Γ (adjoined w L H k) 0) (base : Pf Γ (test Q id p x y) room)
    (i : Force.extend f Γ Δ) {t a b : Fin m} (tr : Pf Δ (tripleF (f H) t a b) 1024) :
    Pf Δ (test Q f t a b) (room+2^229+116) := by
  have small : depth (test Q f t a b) ≤ 256 := by rw [test,depth_rename]; omega
  refine pad (openTriple (d:=room+2^229+20) tr small ?_) (by decide)
  intro l Ξ u m v z c d mem
  rw [renTest]
  let ρ := u ∘ f
  have ext := Force.comp i m
  have h : Pf Ξ (adjoined (w.map ρ) (ρ L) (ρ H) (ρ k)) 0 := carry ext adj
  have casesAt := ap ((atElement h z).right (Mem.cap (descDepth ..) (by decide))) mem
  have r : depth (test Q ρ (u t) (u a) (u b)) ≤ 256 := by rw [test,depth_rename]; omega
  refine pad (branch (e:=room+2^229) casesAt ?_ ?_ (Nat.zero_le _)
    ((poolDepth ..).trans (by decide)) r) (by decide)
  · let Θ := HF.Formula.eq z (ρ k) :: Ξ
    have n : Force.extend id Ξ Θ := EqLogic.keep fun _ hu => .tail _ hu
    have cn := Force.comp ext n
    have root := carry cn base
    rw [renTest] at root
    exact dec cn Q ρ s (ρ p) (ρ x) (ρ y) (ρ j) (ρ k) (u t) (u a) (u b) v z
      (carry cn inRoot) (carry cn outRoot) (c.weaken fun _ h => .tail _ h)
      (d.weaken fun _ h => .tail _ h) (get List.mem_cons_self) root
  · let Θ := pool (w.map ρ) (ρ L) z :: Ξ
    have n : Force.extend id Ξ Θ := EqLogic.keep fun _ hu => .tail _ hu
    have cn := Force.comp ext n
    exact pad (fromPool (a:=u a) (b:=u b) (t:=u t) (l:=v) (z:=z) s old cn
      (c.weaken fun _ h => .tail _ h) (d.weaken fun _ h => .tail _ h)
      (get List.mem_cons_self)) (by decide)

private theorem proveCases
    (dec : Decode Γ) (a : Pf Γ (ordered x y j) 48) (b : Pf Γ (ordered p j k) 48)
    (h : Pf Γ (adjoined w L H k) 0) : Cases Γ w L H p x y := by
  intro Q s root old
  let R := tripleF H.succ.succ.succ 2 1 0
  let Θ := R :: fresh (fresh (fresh Γ))
  let ρ : Fin n → Fin (n+3) := fun i => i.succ.succ.succ
  have lift : ∀ {k : Nat} {Γ : List (HF.Formula k)}, Force.extend Fin.succ Γ (fresh Γ) :=
    fun _ hu => List.mem_map_of_mem hu
  have i : Force.extend ρ Γ Θ := fun _ hu =>
    .tail _ (Force.comp lift (Force.comp lift lift) _ hu)
  have t : Pf Θ (tripleF (ρ H) 2 1 0) 1024 := get List.mem_cons_self
  have out := reason dec s old a b h root i t
  have eq : test Q ρ 2 1 0 = Q := by
    have id' : Fin.cases 0 (Fin.cases 1 (Fin.cases 2 ρ)) = id :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
    rw [test,id',renameId]
  rw [eq] at out
  apply out.impI.allI.allI.allI.enlarge _ (by decide)
  have d : depth R = 30 := rfl
  simp only [K,price,depth,d]; omega

theorem graphOfEntry
    (dec : Decode Γ) (a : Pf Γ (ordered x y j) 48) (b : Pf Γ (ordered p j k) 48)
    (h : Pf Γ (adjoined w L H k) 0) : Graph Γ w L H p x y := by
  refine ⟨?_,retain h,?_⟩
  · exact pad (put a b (pad (h.left (Mem.cap (addDepth ..) (by decide))) (by decide))) (by decide)
  · intro m Ξ f i
    exact proveCases (j:=f j) (k:=f k) (dec.map i) (carry i a) (carry i b) (carry i h)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # Ordered pair witnesses and the filtered union construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Ω : List (HF.Formula 1)} {L k : Fin n}

/-- The element to add can be any set. The collection need not have
a table property, and its members need not be graphs. -/
def filtered (w : Site n) (L k : Fin n) :=
  ex (adjoined (w.map Fin.succ) L.succ 0 k.succ)

def filteredLaw : HF.Formula 0 := closeFour (filtered ⟨2,3,3⟩ 1 0)

theorem filteredDepth (w : Site n) (L k : Fin n) : depth (filtered w L k) ≤ 99 := by
  rw [filtered,depth_ex]; exact Nat.add_le_add_right (addDepth ..) 3

theorem filterAt (h : Closed Γ Ω) (hyp : closedAtInput filteredLaw ∈ Ω)
    (w : Site n) (L k : Fin n) : Pf Γ (filtered w L k) 10 :=
  fourAt h hyp ((filteredDepth ..).trans (by decide)) k L w.carrier w.order

theorem adjoinWith (h : Closed Γ Ω) (dec : Decode Γ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ (w : Site m) (L k : Fin m), Pf Δ (filtered w L k) 4096)
    (w : Site n) (L p x y : Fin n) :
    Adjoin Γ w L p x y := by
  intro q bound step
  have t := Order.makePairs (h _ pair) x y
  refine pad (openOne (e:=2^233+96) t (of_decide_eq_true rfl)
      (bound.trans (by decide)) ?_) (by decide)
  intro Γ₁ a xy
  have t' := Order.makePairs ((h.map a) _ pair) p.succ 0
  refine pad (openOne (e:=2^233+48) t' (of_decide_eq_true rfl)
      (by rw [depth_rename]; exact bound.trans (by decide)) ?_) (by decide)
  intro Γ₂ b pi
  let w₂ := w.map (Fin.succ ∘ Fin.succ)
  have u := filter (Force.comp a b) w₂ L.succ.succ 0
  refine pad (openOne (e:=2^233) u ((filteredDepth ..).trans (by decide))
      (by rw [depth_rename,depth_rename]; exact bound.trans (by decide)) ?_) (by decide)
  intro Γ₃ c add
  rw [Line.rename_comp,Line.rename_comp]
  have j := Force.comp a (Force.comp b c)
  have i : Pf Γ₃ (ordered x.succ.succ.succ y.succ.succ.succ 2) 48 :=
    pad (carry (Force.comp b c) xy) (by decide)
  have o : Pf Γ₃ (ordered p.succ.succ.succ 2 1) 48 := pad (carry c pi) (by decide)
  exact step j 0 (graphOfEntry (dec.map j) i o add)

theorem adjoin (h : Closed Γ Ω) (dec : Decode Γ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) (w : Site n) (L p x y : Fin n) :
    Adjoin Γ w L p x y :=
  adjoinWith h dec pair
    (fun i w L k => pad (filterAt (h.map i) filter w L k) (by decide)) w L p x y

theorem build (a : Instances Ω) (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) (dec : Decode (context Ω))
    (bound : Pf (context Ω) (domain site 2 3) (2^234)) : Construction Ω := by
  let Γ := withDomain (context Ω) site 2 3
  have i : Force.extend Fin.succ (context Ω) Γ := liftBind
  have j : Force.extend Fin.succ Γ (withFamily (context Ω) site 2 3) := liftBind
  have k := Force.comp i j
  have h := atBase Ω
  exact ⟨bound,instances (h.map i) a _ _,adjoin (h.map k) (dec.map k) pair filter _ _ _ _ _⟩

theorem ofInstances (a : Instances Ω) (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) (dec : Decode (context Ω))
    (bound : Pf (context Ω) (domain site 2 3) (2^234)) : EqLaw Ω :=
  ofConstruction (build a pair filter dec bound)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
