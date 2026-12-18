import Q5Bounds.Q5.Lower.Frontend.CodeEquationFinish
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode
import Q5Bounds.Q5.Lower.Frontend.CodeChainActive

/-! # Triple decoding and upper bounds from three applications of Union -/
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
open SetArithmetic (three)
variable {Ω : List (HF.Formula 1)} {u v j k : Fin n}

theorem env (eqs : Order.Equality Ω) : EqEnv (context Ω) :=
  let h := atBase Ω
  ⟨h _ eqs.refl,h _ eqs.symm,h _ eqs.trans,h _ eqs.mem⟩

/-- Transport the second reading to the first code, then compare both
coordinates with the ordered pair hypotheses discharged. -/
theorem comparePairs (eqs : EqEnv Γ) (h : Pf Γ (ordered x y j) 48)
    (t : Pf Γ (ordered u v k) 48) (kj : Pf Γ (.eq k j) d) :
    Pf Γ (.eq x u) (d+1024) ∧ Pf Γ (.eq y v) (d+1024) := by
  let P := ordered (0 : Fin 3) 1 2
  have c : depth P ≤ 40 := by decide
  have same : ∀ i, Pf Γ (.eq (three u v k i) (three u v j i)) (d+2) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact pad (eqs.refl u) (by omega)
    · exact pad (eqs.refl v) (by omega)
    · exact pad kj (by omega)
  have s : Pf Γ ((ordered u v k).imp (ordered u v j)) (d+2+69+12*depth P) :=
    eqs.substitute P (c.trans (by decide)) (three u v k) (three u v j) same
  have r := ((eqs.push (ordered x y j)).push (ordered u v j)).components
    (x:=x) (y:=y) (u:=u) (v:=v) (w:=j) (.tail _ List.mem_cons_self) List.mem_cons_self
  have a : Pf Γ (andF (.eq x u) (.eq y v)) (d+990) := by
    apply ((r.impI.impI.mp h).mp (ap s t)).enlarge
    · have a : depth (ordered x y j) ≤ 40 := of_decide_eq_true rfl
      have b : depth (ordered u v j) ≤ 40 := of_decide_eq_true rfl
      simp only [price,depth,depth_and,K]
      omega
    · omega
  exact ⟨pad (a.left (of_decide_eq_true rfl)) (by omega),
    pad (a.right (of_decide_eq_true rfl)) (by omega)⟩

theorem decode (eqs : EqEnv Γ) : Decode Γ := by
  intro m Δ f i r Q τ small p x y j k t a b l z inner outer inner' outer' zk root
  have h := eqs.map i
  obtain ⟨pt,jl⟩ := comparePairs h outer outer' zk
  obtain ⟨xa,yb⟩ := comparePairs h inner inner' (h.symm jl)
  let σ : Fin (r+3) → Fin m := Fin.cases y (Fin.cases x (Fin.cases p τ))
  let ρ : Fin (r+3) → Fin m := Fin.cases b (Fin.cases a (Fin.cases t τ))
  have same : ∀ i, Pf Δ (.eq (σ i) (ρ i)) 2053 := by
    refine Fin.cases yb (Fin.cases xa (Fin.cases ?_ ?_))
    · exact pad pt (by decide)
    · intro s
      exact pad (h.refl (τ s)) (by decide)
  have step := h.substitute Q (small.trans (by decide)) σ ρ same
  exact pad (ap step root) (by unfold room; omega)

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Order.make from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

def joinIn (S z : Fin n) := ex (andF (.mem 0 S.succ) (.mem z.succ 0))
def join (S T : Fin n) : HF.Formula n :=
  .all (andF ((HF.Formula.mem 0 T.succ).imp (joinIn S.succ 0))
             ((joinIn S.succ 0).imp (.mem 0 T.succ)))

variable {S T U D : Fin n}

def Unions (Γ : List (HF.Formula n)) :=
  rename (Fin.elim0 : Fin 0 → Fin n) (PureZFCore.sentence .union) ∈ Γ

theorem Unions.map (a : Unions Γ) (i : Force.extend f Γ Δ) : Unions Δ := i _ a

theorem Unions.give (a : Unions Γ) (S : Fin n) : Pf Γ (ex (join S.succ 0)) 2 := by
  have g : Deriv Γ (.all (ex (join 1 0))) 0 0 := .hyp a
  exact (g.allE S).enlarge (of_decide_eq_true rfl) le_rfl

theorem joinIntro (h : Pf Γ (join S T) 0) (a : Pf Γ (.mem x S) d)
    (b : Pf Γ (.mem z x) e) : Pf Γ (.mem z T) (max d e + 37) := by
  have h' : Pf Γ (andF ((HF.Formula.mem z T).imp (joinIn S z))
      ((joinIn S z).imp (.mem z T))) 2 :=
    (h.allE z).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf Γ (joinIn S z) (max d e+36) :=
    Deriv.exI x (a.andI b (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad (ap (h'.right (of_decide_eq_true rfl)) t) (by omega)

/-- Every four-edge path from S ends in D. -/
def Covers (Γ : List (HF.Formula n)) (S D : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x b a z, Pf Δ (.mem x (f S)) 80 → Pf Δ (.mem b x) 80 →
      Pf Δ (.mem a b) 80 → Pf Δ (.mem z a) 80 → Pf Δ (.mem z (f D)) 191

theorem Covers.map (cover : Covers Γ S D) (i : Force.extend f Γ Δ) : Covers Δ (f S) (f D) :=
  fun j => cover (Force.comp i j)

theorem paths (a : Pf Γ (join S T) 0) (b : Pf Γ (join T U) 0)
    (c : Pf Γ (join U D) 0) : Covers Γ S D := by
  intro m Δ f i x b' a' z hx hb ha hz
  have first : Pf Δ (join (f S) (f T)) 0 := carry i a
  have second : Pf Δ (join (f T) (f U)) 0 := carry i b
  have third : Pf Δ (join (f U) (f D)) 0 := carry i c
  exact joinIntro third (joinIntro second (joinIntro first hx hb) ha) hz

variable {goal : HF.Formula n}

theorem flatten (h : Unions Γ) (S : Fin n) (small : depth goal ≤ 256)
    (step : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
        Force.extend f Γ Δ → ∀ D, Covers Δ (f S) D → Pf Δ (rename f goal) d) :
    Pf Γ goal (d+146) := by
  refine pad (openOne (e:=d+98) (h.give S) (of_decide_eq_true rfl) small ?_) (by omega)
  intro Γ₁ i a
  refine pad (openOne (e:=d+50) ((h.map i).give 0) (of_decide_eq_true rfl)
    (by rw [depth_rename]; exact small) ?_) (by omega)
  intro Γ₂ j b
  refine pad (openOne (e:=d) ((h.map (Force.comp i j)).give 0) (of_decide_eq_true rfl)
    (by rw [depth_rename,depth_rename]; exact small) ?_) (by omega)
  intro Γ₃ k c
  rw [Line.rename_comp,Line.rename_comp]
  exact step (Force.comp i (Force.comp j k)) 0
    (paths (T:=2) (U:=1) (carry (Force.comp j k) a) (carry k b) c)

theorem makeSet (pair : Order.pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (ex (doubleton x.succ y.succ 0)) 4 :=
  Order.make pair x y

theorem boundedOn (eqs : EqEnv Γ) (w : Site n) (cover : Covers Γ S D)
    (a : Pf Γ (.mem x S) 80) : Pf Γ (bounded w D x) 396 := by
  let Γ₁ := Γ.map (rename Fin.succ)
  let Γ₂ := bind Γ₁ (leftChild w x)
  let ρ := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have i : Force.extend ρ Γ Γ₂ := Force.comp
    (show Force.extend Fin.succ Γ Γ₁ from fun _ h => List.mem_map_of_mem h) liftBind
  have h : Pf Γ₂ (EqLogic.active (w.map ρ) 1 0 (ρ x)) 0 := get List.mem_cons_self
  have t : Pf Γ₂ (.mem 0 (ρ D)) 386 := by
    refine Foundation.Chain.fromActive (e:=191) (eqs.map i) (of_decide_eq_true rfl) ?_ h
    intro m Δ f j u b zu ub bx
    exact cover (Force.comp i j) (f (ρ x)) b u (f 0) (carry (Force.comp i j) a) bx ub zu
  have b := boundedDepth w D x
  apply t.impI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,bounded] at b ⊢
  omega

theorem domainDepth (w : Site n) (x y : Fin n) : depth (domain w x y) ≤ 95 := by
  rw [domain,depth_ex]
  exact Nat.add_le_add_right (boundsDepth ..) 3

theorem boundOn (eqs : EqEnv Γ) (w : Site n) (cover : Covers Γ S D)
    (a : Pf Γ (doubleton x y S) 0) : Pf Γ (domain w x y) 432 := by
  have t := pad a (show 0 ≤ 48 by decide)
  have l := boundedOn eqs w cover (eqs.leftMem t)
  have r := boundedOn eqs w cover (eqs.rightMem t)
  exact Deriv.exI D (l.andI r (Mem.cap (boundsDepth ..) (by decide)))
    (Mem.cap (domainDepth ..) (by decide))

theorem allBounded (eqs : EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (union : Unions Γ)
    (w : Site n) (x y : Fin n) : Pf Γ (domain w x y) 626 := by
  have r := (domainDepth w x y).trans (show 95 ≤ 256 by decide)
  refine openOne (e:=578) (makeSet pair x y) (of_decide_eq_true rfl) r ?_
  intro Γ₁ i t
  refine flatten (d:=432) (union.map i) 0 (by rw [depth_rename]; exact r) ?_
  intro m Δ f j D cover
  rw [Line.rename_comp]
  exact boundOn (eqs.map (Force.comp i j)) (w.map (f ∘ Fin.succ)) cover
    (x:=f x.succ) (y:=f y.succ) (carry j t)

theorem ofFilter (a : Instances Ω) (eqs : Order.Equality Ω)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω)
    (union : closedAtInput (PureZFCore.sentence .union) ∈ Ω)
    (filter : closedAtInput filteredLaw ∈ Ω) : EqLaw Ω :=
  ofInstances a pair filter (decode (env eqs)) (pad (allBounded (env eqs) (Order.pairIn pair)
    (atBase Ω _ union) site 2 3) (by decide))

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
