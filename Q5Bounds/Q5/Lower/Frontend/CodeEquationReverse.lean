import Q5Bounds.Q5.Lower.Frontend.CodeEquationLookup

/-! # Building the reverse equality implication from a bounded family of graphs -/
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

variable {s u v a b D L H : Fin n}

def bounded (w : Site n) (D x : Fin n) :=
  HF.Formula.all (.all (.imp (leftChild w x) (.mem 0 D.succ.succ)))

def bounds (w : Site n) (D x y : Fin n) := andF (bounded w D x) (bounded w D y)

def domain (w : Site n) (x y : Fin n) :=
  ex (bounds (w.map Fin.succ) 0 x.succ y.succ)

theorem boundedDepth (w : Site n) (D x : Fin n) : depth (bounded w D x) ≤ 89 := by
  have a := EqLogic.activeDepth (w.map (Fin.succ ∘ Fin.succ)) 1 0 x.succ.succ
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (max_le a (Nat.zero_le _))))

theorem boundsDepth (w : Site n) (D x y : Fin n) : depth (bounds w D x y) ≤ 92 := by
  have a := boundedDepth w D x
  have b := boundedDepth w D y
  rw [bounds,depth_and]; omega

theorem child (t : Pf Γ (bounded w D x) 24) (act : Pf Γ (EqLogic.active w s u x) 0) :
    Pf Γ (.mem u D) 512 := by
  have a := boundedDepth w D x
  have h : Pf Γ ((EqLogic.active w s u x).imp (.mem u D)) 28 := by
    apply ((t.allE s).allE u).enlarge _ le_rfl
    simp only [bounded,K,price,depth,depth_rename,rename] at a ⊢; omega
  exact pad (ap h act) (by decide)

theorem uncurry (h : Pf Γ (included w p x y) 24) : Pf Γ (direct w p x y) 40 := by
  have r := Mem.cap (EqLogic.inclDepth w p x y) (by decide)
  have k := Mem.cap (directDepth w p x y) (by decide)
  rw [directShape] at k ⊢
  let Λ := bind Γ (first w p)
  have v : Pf Λ (first w p) 0 := get List.mem_cons_self
  have f := (h.fresh.enlarge (max_le le_rfl r) le_rfl).weaken (Θ:=Λ) fun _ i => .tail _ i
  have c : price (first w p) ≤ K := of_decide_eq_true rfl
  have b := ap (ap f (v.left c)) (v.right c)
  apply b.impI.allI.enlarge _ (by decide)
  simp only [price,depth] at k ⊢; omega

private theorem grant (keep : Retain Γ w L H) (tableAt : Pf Γ (table w D L) 512)
    (left : Pf Γ (bounded w D x) 24) (right : Pf Γ (bounded w D y) 24) (p : Fin n) :
    Step Γ (direct w p x y) (side w H p x y) (2^230+144+264) := by
  apply mapLine
  intro _ _
  let Λ := eqAt (w.map shift) 1 3 0 :: inner Γ w p x y
  let w' := w.map shift
  have i : Force.extend shift Γ Λ := fun _ hu => .tail _ (intoInner Γ w p x y _ hu)
  have lx : Pf Λ (EqLogic.active w' 4 3 (shift x)) 0 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have ry : Pf Λ (EqLogic.active w' 1 0 (shift y)) 0 := get (.tail _ List.mem_cons_self)
  have low : Pf Λ (Mem.link w' 1 2) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have a : Pf Λ (bounded w' (shift D) (shift x)) 24 := carry i left
  have b : Pf Λ (bounded w' (shift D) (shift y)) 24 := carry i right
  have validAt := low.left (Mem.cap (Mem.linkDepth ..) (by decide))
  exact lookup (keep.map i) (keepTable i tableAt) (pad validAt (by decide))
    (child a lx) (child b ry) (get List.mem_cons_self)

theorem rootSides (keep : Retain Γ w L H) (tableAt : Pf Γ (table w D L) 512)
    (domainAt : Pf Γ (bounds w D x y) 0) (both : Pf Γ (bothSides w p x y) 0) :
    Pf Γ (sides w H p x y) (2^231) := by
  have cap := Mem.cap (boundsDepth w D x y) (by decide)
  have room := Mem.cap (bothDepth w p x y) (by decide)
  have l := grant keep tableAt (domainAt.left cap) (domainAt.right cap) p
  have r := grant keep tableAt (domainAt.right cap) (domainAt.left cap) p
  have a := useStep l (uncurry (both.left room))
    ((directDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  have b := useStep r (uncurry (both.right room))
    ((directDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  exact pad (a.andI b (Mem.cap (sidesDepth ..) (by decide))) (by decide)

private theorem inherited (keep : Retain Γ w L H) {U W : Fin n}
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24)
    (c : Pf Γ (.mem g W) 24) (h : Pf Γ (good w g) 1024) (p x y : Fin n) :
    Step Γ (side w g p x y) (side w H p x y) (2^230+264) := by
  apply mapLine
  intro _ _
  let Λ := tripleF (shift g) 1 3 0 :: inner Γ w p x y
  have i : Force.extend shift Γ Λ := fun _ hu => .tail _ (intoInner Γ w p x y _ hu)
  exact keep i (shift U) (shift W) (shift g) 1 3 0 (carry i a) (carry i b) (carry i c)
    (carryGood i h) (get List.mem_cons_self)

theorem oldSides (keep : Retain Γ w L H) {U W : Fin n}
    (a : Pf Γ (.mem U L) 24) (b : Pf Γ (.mem W U) 24)
    (c : Pf Γ (.mem g W) 24) (h : Pf Γ (good w g) 1024)
    (old : Pf Γ (tripleF g p x y) 1024) : Pf Γ (sides w H p x y) (2^231) := by
  have s := applyGood h old
  have cap := Mem.cap (sidesDepth w g p x y) (by decide)
  have l := useStep (inherited keep a b c h p x y) (s.left cap)
    ((sideDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  have r := useStep (inherited keep a b c h p y x) (s.right cap)
    ((sideDepth ..).trans (by decide)) ((sideDepth ..).trans (by decide))
  exact pad (l.andI r (Mem.cap (sidesDepth ..) (by decide))) (by decide)

/-- Instantiate the displayed slots t,a,b of a test on decoded triples. -/
def test (Q : HF.Formula (n+3)) (f : Fin n → Fin m) (t a b : Fin m) :=
  rename (Fin.cases b (Fin.cases a (Fin.cases t f))) Q

def every (H : Fin n) (Q : HF.Formula (n+3)) :=
  HF.Formula.all (.all (.all (.imp (tripleF H.succ.succ.succ 2 1 0) Q)))

/-- The two cases are independent of the forcing clauses of the test. -/
def Cases (Γ : List (HF.Formula n)) (w : Site n) (L H p x y : Fin n) : Prop :=
  ∀ (Q : HF.Formula (n+3)), depth Q ≤ 100 →
  Pf Γ (test Q id p x y) (2^231) →
  (∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ U W g t a b,
    Pf Ξ (.mem U (f L)) 24 → Pf Ξ (.mem W U) 24 → Pf Ξ (.mem g W) 24 →
    Pf Ξ (good (w.map f) g) 1024 → Pf Ξ (tripleF g t a b) 1024 →
    Pf Ξ (test Q f t a b) (2^231)) → Pf Γ (every H Q) (2^232)

structure Graph (Γ : List (HF.Formula n)) (w : Site n) (L H p x y : Fin n) : Prop where
  root : Pf Γ (tripleF H p x y) (2^232)
  retain : Retain Γ w L H
  cases : ∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → Cases Ξ (w.map f) (f L) (f H) (f p) (f x) (f y)

theorem certifyGraph (g : Graph Γ w L H p x y)
    (tableAt : Pf Γ (table w D L) 512) (domainAt : Pf Γ (bounds w D x y) 0)
    (both : Pf Γ (bothSides w p x y) 0) : Pf Γ (eqAt w p x y) (2^232+36) := by
  let up : Fin n → Fin (n+3) := fun i => i.succ.succ.succ
  let Q := sides (w.map up) (up H) 2 1 0
  have h : Pf Γ (good w H) (2^232) := by
    apply g.cases (EqLogic.keep (Γ:=Γ) (Δ:=Γ) fun _ h => h) Q ((sidesDepth ..).trans (by decide))
    · exact rootSides g.retain tableAt domainAt both
    · intro m Ξ f j U W g' t a b i k l valid old
      exact oldSides (Retain.map g.retain j) i k l valid old
  exact certify h g.root

/-- Construct the union of the good graphs and adjoin one entry.
The input family L may be arbitrary. -/
def Adjoin (Γ : List (HF.Formula n)) (w : Site n) (L p x y : Fin n) : Prop :=
  ∀ (q : HF.Formula n), depth q ≤ 100 →
  (∀ {m : Nat} {Ξ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Ξ → ∀ H, Graph Ξ (w.map f) (f L) H (f p) (f x) (f y) →
    Pf Ξ (rename f q) (2^233)) → Pf Γ q (2^234)

def backwards (w : Site n) (p x y : Fin n) := (bothSides w p x y).imp (eqAt w p x y)

theorem backDepth (w : Site n) (p x y : Fin n) : depth (backwards w p x y) ≤ 95 :=
  Nat.succ_le_succ (max_le (bothDepth ..) ((EqLogic.eqDepth ..).trans (by decide)))

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
theorem renBack (f : Fin n → Fin m) :
    rename f (backwards w p x y) = backwards (w.map f) (f p) (f x) (f y) := by
  rw [backwards,rename,EqLogic.renEq,bothSides,Line.rename_and,EqLogic.renIncl,EqLogic.renIncl]
  rfl

/-- The graph can be made before using either inclusion. -/
theorem withTable (join : Adjoin Γ w L p x y)
    (tableAt : Pf Γ (table w D L) 512) (domainAt : Pf Γ (bounds w D x y) 0) :
    Pf Γ (backwards w p x y) (2^234) := by
  apply join _ ((backDepth ..).trans (by decide))
  intro m Ξ f i H g
  rw [renBack]
  let w' := w.map f
  let Θ := bothSides w' (f p) (f x) (f y) :: Ξ
  have j : Force.extend id Ξ Θ := EqLogic.keep fun _ h => .tail _ h
  have raised : Graph Θ w' (f L) H (f p) (f x) (f y) :=
    ⟨g.root.weaken (fun _ h => .tail _ h),Retain.map g.retain j,fun k => g.cases (Force.comp j k)⟩
  have b : Pf Θ (bounds w' (f D) (f x) (f y)) 0 := carry (Force.comp i j) domainAt
  have kj := Force.comp i j
  have kq := keepTable kj tableAt
  have k := certifyGraph raised kq b (get List.mem_cons_self)
  apply k.impI.enlarge _ (by decide)
  exact max_le le_rfl (Mem.cap (backDepth ..) (by decide))

def withDomain (Γ : List (HF.Formula n)) (w : Site n) (x y : Fin n) :=
  bind Γ (bounds (w.map Fin.succ) 0 x.succ y.succ)
def withFamily (Γ : List (HF.Formula n)) (w : Site n) (x y : Fin n) :=
  bind (withDomain Γ w x y) (table (w.map (Fin.succ ∘ Fin.succ)) 1 0)

theorem reverse (bound : Pf Γ (domain w x y) (2^234))
    (c : Collection (withDomain Γ w x y) (w.map Fin.succ) 0)
    (add : Adjoin (withFamily Γ w x y) (w.map (Fin.succ ∘ Fin.succ)) 0
      p.succ.succ x.succ.succ y.succ.succ) :
    Pf Γ (backwards w p x y) (2^234+96) := by
  let w' := w.map Fin.succ
  have s := collect c
  have r := Mem.cheap (backDepth w p x y) (by decide)
  have k : price (domain w x y) + 64 ≤ K := by
    have a := boundsDepth w' 0 x.succ y.succ
    rw [domain,price,depth_ex]; unfold w' at a; unfold K; omega
  refine bound.exE (e:=2^234+48) ?_ k r
  rw [renBack]
  refine (s.exE (e:=2^234) (q:=backwards w' p.succ x.succ y.succ) ?_
    (Mem.cheap (tablesDepth ..) (by decide)) (Mem.cheap (backDepth ..) (by decide))).enlarge
    le_rfl (by decide)
  rw [renBack]
  exact withTable (D:=1) add (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self))

structure Construction (Ω : List (HF.Formula 1)) : Prop where
  boundedChildren : Pf (context Ω) (domain site 2 3) (2^234)
  collection : Collection (withDomain (context Ω) site 2 3) (site.map Fin.succ) 0
  adjoin : Adjoin (withFamily (context Ω) site 2 3) (site.map (Fin.succ ∘ Fin.succ))
    0 2 4 5

theorem ofConstruction {Ω : List (HF.Formula 1)} (h : Construction Ω) : EqLaw Ω := by
  have a := forward (context Ω) site 0 2 3
  have b := reverse (p:=0) h.boundedChildren h.collection h.adjoin
  have k := EqLogic.eqDepth site 0 2 3
  have l := bothDepth site 0 2 3
  have tst := a.andI b (by
    simp only [price,depth_and,backwards,depth,K]; omega)
  apply (tst.weaken (Θ:=valid site 0 :: context Ω) fun _ i => .tail _ i).impI.enlarge _ (by decide)
  simp only [price,depth_and,backwards,depth,K,valid]; omega

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
