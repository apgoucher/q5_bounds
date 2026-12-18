import Q5Bounds.Q5.Lower.Frontend.CodeEquationUnion

/-! # Constructing the new graph using one ordinary Separation instance -/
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

open SetProof.Order (EqEnv)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
variable {Ω : List (HF.Formula 1)} {A H L k D B C : Fin n}

def eligible (w : Site n) (k L z : Fin n) := orF (.eq z k) (pool w L z)
def target (w : Site n) (A k L z : Fin n) := andF (.mem z A) (eligible w k L z)
def atCandidate (w : Site n) (A k L H z : Fin n) :=
  andF ((HF.Formula.mem z H).imp (target w A k L z)) ((target w A k L z).imp (.mem z H))

def subsetLaw (w : Site n) (A k L H : Fin n) :=
  HF.Formula.all (atCandidate (w.map Fin.succ) A.succ k.succ L.succ H.succ 0)
def separate (w : Site n) (A k L : Fin n) :=
  ex (subsetLaw (w.map Fin.succ) A.succ k.succ L.succ 0)

/-- Ordinary Separation for z=k ∨ ∃ U∈L, ∃ W∈U, ∃ g∈W, Good(g) ∧ z∈g.
The five universally closed slots are A, k, L, P, R. -/
def separation : HF.Formula 0 := closeFive (separate ⟨3,4,4⟩ 0 1 2)

theorem eligibleDepth (w : Site n) (k L z : Fin n) : depth (eligible w k L z) ≤ 88 := by
  have a := poolDepth w L z
  simp only [eligible,orF,LaverWA0.VonNeumannArithmetic.neg,depth]
  omega

theorem targetDepth (w : Site n) (A k L z : Fin n) : depth (target w A k L z) ≤ 91 := by
  have a := eligibleDepth w k L z
  simp only [target,depth_and,depth]
  omega

theorem candidateDepth (w : Site n) (A k L H z : Fin n) :
    depth (atCandidate w A k L H z) ≤ 95 := by
  have a := targetDepth w A k L z
  simp only [atCandidate,depth_and,depth]
  omega

theorem separateDepth (w : Site n) (A k L : Fin n) : depth (separate w A k L) ≤ 99 := by
  rw [separate,depth_ex,subsetLaw,depth]
  exact Nat.add_le_add_right (Nat.succ_le_succ (candidateDepth ..)) 3

theorem separateAt (h : Closed Γ Ω) (sep : closedAtInput separation ∈ Ω)
    (w : Site n) (A k L : Fin n) : Pf Γ (separate w A k L) 10 :=
  fiveAt h sep ((separateDepth ..).trans (by decide)) A k L w.carrier w.order

theorem useSubset (a : Pf Γ (subsetLaw w A k L H) 0) (z : Fin n) :
    Pf Γ (atCandidate w A k L H z) 2 := by
  have small := candidateDepth (w.map Fin.succ) A.succ k.succ L.succ H.succ 0
  apply (a.allE z).enlarge _ le_rfl
  simp only [price,K,depth]
  omega

theorem fromTarget (a : Pf Γ (subsetLaw w A k L H) 0) (b : Pf Γ (.mem z A) 512)
    (c : Pf Γ (eligible w k L z) 30) : Pf Γ (.mem z H) 537 :=
  ap ((useSubset a z).right (Mem.cap (candidateDepth ..) (by decide)))
    (b.andI c (Mem.cap (targetDepth ..) (by decide)))

theorem eligibleSelf (eqs : EqEnv Γ) (w : Site n) (k L : Fin n) :
    Pf Γ (eligible w k L k) 30 := by
  have a := poolDepth w L k
  let t := (HF.Formula.eq k k).imp .bot
  have b : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have c := ap b ((eqs.push t).refl k)
  have d := Order.extra ((pool w L k).imp .bot) c
  apply d.impI.classical.impI.enlarge _ (by decide)
  simp only [price,K,t,depth]; omega

theorem eligiblePool (b : Pf Γ (pool w L z) 0) (k : Fin n) :
    Pf Γ (eligible w k L z) 30 := by
  have a := poolDepth w L z
  apply (Order.extra ((HF.Formula.eq z k).imp .bot) b).impI.enlarge _ (by decide)
  simp only [price,K,depth]; omega

theorem toEligible (a : Pf Γ (subsetLaw w A k L H) 0) (z : Fin n) :
    Pf Γ ((HF.Formula.mem z H).imp (eligible w k L z)) 53 := by
  have h := (useSubset a z).left (Mem.cap (candidateDepth ..) (by decide))
  have b : Pf (.mem z H :: Γ) (.mem z H) 0 := get List.mem_cons_self
  have t : Pf (.mem z H :: Γ) (target w A k L z) 27 := ap (Order.extra _ h) b
  apply (t.right (Mem.cap (targetDepth ..) (by decide))).impI.enlarge _ le_rfl
  have s := eligibleDepth w k L z
  simp only [price,K,depth]
  omega

/-- A need only bound the pool, with arbitrary extra members. -/
structure PoolBound (Γ : List (HF.Formula n)) (A k L : Fin n) : Prop where
  root : Pf Γ (.mem k A) 512
  all : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ (w : Site m) (z : Fin m),
      Pf Δ (pool w (f L) z) 0 → Pf Δ (.mem z (f A)) 512

theorem PoolBound.map (a : PoolBound Γ A k L) (i : Force.extend f Γ Δ) :
    PoolBound Δ (f A) (f k) (f L) :=
  ⟨carry i a.root, fun j => a.all (Force.comp i j)⟩

theorem poolBound (eqs : EqEnv Γ) (cover : Covers Γ L D)
    (one : Pf Γ (doubleton k k B) 0) (both : Pf Γ (doubleton D B C) 0)
    (u : Pf Γ (join C A) 0) : PoolBound Γ A k L := by
  have b := eqs.rightMem (pad both (by decide))
  have t := eqs.leftMem (pad both (by decide))
  have l := eqs.leftMem (pad one (by decide))
  refine ⟨pad (joinIntro u b l) (by decide),?_⟩
  intro m Δ f i w z h
  refine pad (openPool (a:=.mem z (f A)) (d:=228) (pad h (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro r Ξ g j U W G a b c _ mem
  have path := cover (Force.comp i j) U W G (g z) (pad a (by decide)) (pad b (by decide))
    (pad c (by decide)) (pad mem (by decide))
  have un : Pf Ξ (join (g (f C)) (g (f A))) 0 := carry (Force.comp i j) u
  exact joinIntro un (carry (Force.comp i j) t) path

theorem hitPool (a : PoolBound Γ A k L) (sep : Pf Γ (subsetLaw w A k L H) 0)
    (z : Fin n) : Pf Γ ((pool w L z).imp (.mem z H)) 539 := by
  let Δ := pool w L z :: Γ
  have h : Pf Δ (pool w L z) 0 := get List.mem_cons_self
  have i : Force.extend id Γ Δ := EqLogic.keep fun _ h => .tail _ h
  have t := fromTarget (Order.extra (pool w L z) sep) (a.all i w z h) (eligiblePool h k)
  apply t.impI.enlarge _ le_rfl
  have b := poolDepth w L z
  simp only [price,K,depth]; omega

theorem realise (eqs : EqEnv Γ) (a : PoolBound Γ A k L) (sep : Pf Γ (subsetLaw w A k L H) 0) :
    Pf Γ (adjoined w L H k) 591 := by
  have root := fromTarget sep a.root (eligibleSelf eqs w k L)
  let Δ := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ h => List.mem_map_of_mem h
  have sep' : Pf Δ (subsetLaw (w.map Fin.succ) A.succ k.succ L.succ H.succ) 0 := carry i sep
  have desc : Pf Δ (describe (w.map Fin.succ) L.succ H.succ k.succ 0) 563 :=
    (hitPool (a.map i) sep' 0).andI (toEligible sep' 0) (Mem.cap (descDepth ..) (by decide))
  have all : Pf Γ (.all (describe (w.map Fin.succ) L.succ H.succ k.succ 0)) 567 := by
    apply desc.allI.enlarge _ le_rfl
    have b := descDepth (w.map Fin.succ) L.succ H.succ k.succ 0
    simp only [price,K,depth]; omega
  exact root.andI all (Mem.cap (addDepth ..) (by decide))

theorem select (h : Closed Γ Ω) (eqs : EqEnv Γ) (sep : closedAtInput separation ∈ Ω)
    (a : PoolBound Γ A k L) (w : Site n) : Pf Γ (filtered w L k) 651 := by
  refine openOne (e:=603) (separateAt h sep w A k L) ((separateDepth ..).trans (by decide))
    ((filteredDepth ..).trans (by decide)) ?_
  intro Ξ i sub
  exact (realise (eqs.map i) (a.map i) sub).exFresh (Mem.cap (filteredDepth ..) (by decide))

/-- The closed premises use the four elementary equality laws, Pairing,
Union, and a single instance of Separation. -/
structure Sets (Ω : List (HF.Formula 1)) : Prop where
  equality : Order.Equality Ω
  pairing : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω
  union : closedAtInput (PureZFCore.sentence .union) ∈ Ω
  filter : closedAtInput separation ∈ Ω

theorem Sets.env (a : Sets Ω) (h : Closed Γ Ω) : EqEnv Γ :=
  ⟨h _ a.equality.refl,h _ a.equality.symm,h _ a.equality.trans,h _ a.equality.mem⟩

theorem Sets.unions (a : Sets Ω) (h : Closed Γ Ω) : Unions Γ := h _ a.union

theorem Sets.select (a : Sets Ω) (h : Closed Γ Ω) (cover : Covers Γ L D)
    (w : Site n) (k : Fin n) : Pf Γ (filtered w L k) 795 := by
  have r := (filteredDepth w L k).trans (show 99 ≤ 256 by decide)
  refine openOne (e:=747) (makeSet (h _ a.pairing) k k) (of_decide_eq_true rfl) r ?_
  intro Γ₁ i one
  refine openOne (e:=699) (makeSet ((h.map i) _ a.pairing) D.succ 0) (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact r) ?_
  intro Γ₂ j two
  have hj := h.map (Force.comp i j)
  refine openOne (e:=651) ((a.unions hj).give 0) (of_decide_eq_true rfl)
    (by rw [depth_rename,depth_rename]; exact r) ?_
  intro Γ₃ l u
  let m := Force.comp i (Force.comp j l)
  have hl := h.map m
  have e := a.env hl
  have bound := poolBound (B:=2) (C:=1) (k:=k.succ.succ.succ) (A:=0) e
    (cover.map m) (carry (Force.comp j l) one) (carry l two) u
  rw [Line.rename_comp,Line.rename_comp]
  exact Equation.select hl e a.filter bound (w.map (Fin.succ ∘ Fin.succ ∘ Fin.succ))

theorem Sets.filtered (a : Sets Ω) (h : Closed Γ Ω) (w : Site n) (L k : Fin n) :
    Pf Γ (filtered w L k) 941 := by
  refine flatten (d:=795) (a.unions h) L ((filteredDepth ..).trans (by decide)) ?_
  intro m Δ f i D cover
  exact a.select (h.map i) cover (w.map f) (f k)

/-- All three parts of the graph construction, from closed laws alone. -/
theorem Sets.build (sets : Sets Ω) (a : Instances Ω) : Construction Ω := by
  let Γ := withDomain (context Ω) site 2 3
  have i : Force.extend Fin.succ (context Ω) Γ := liftBind
  have j : Force.extend Fin.succ Γ (withFamily (context Ω) site 2 3) := liftBind
  have k := Force.comp i j
  have h := atBase Ω
  have e := sets.env h
  refine ⟨pad (allBounded e (h _ sets.pairing) (sets.unions h) site 2 3)
    (by decide),instances (h.map i) a _ _,?_⟩
  refine adjoinWith (h.map k) (decode (e.map k)) sets.pairing ?_ _ _ _ _ _
  intro m Δ f l w L k'
  exact pad (sets.filtered ((h.map k).map l) w L k') (by decide)

theorem ofSets (sets : Sets Ω) (a : Instances Ω) : EqLaw Ω :=
  ofConstruction (sets.build a)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
