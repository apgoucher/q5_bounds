import Q5Bounds.Q5.Lower.Frontend.CodeRowMPSuccessor

/-! # Numerical assumptions of the MP parse

Unpair v into l and r. Split each of l and r into a head and payload,
and each head into an index and formula. Thus the formulas B,C are
already named, including C when the implication test fails. In the
latter case the badMP report reads the right header as a pair and
the positive comparison in badMP would identify C as J(7,J(B,F)).
Use the negative of that comparison for the report.

The small context keeps arithmetic, the old root and the five graph
rows. It contains no decoder book or screen. Keep the denial of
rejection in the conclusion until after eliminating all ten witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}

open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep
open private DecoderArithmetic.eliminate DecoderArithmetic.Closed.map
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticSplit
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open Q5Bounds.Choice.SetForcing

abbrev Ξ := Rejection.rowOf laws
def base : List (HF.Formula 17) :=
  [number 12,number 16,pairAt Line.requestRoot 12 16,.eq 7 16,number 11,
   pairAt reach 7 11,number 6,number 5,number 4,shape 11 6 5 4,numeralF 3 28,.eq 5 3,
   number 10,pairAt head 11 10] ++ (NumberSetup.seed :: laws).map (Order.closed 17)

theorem closedIn {u : HF.Formula 0} (i : u ∈ NumberSetup.seed :: laws) :
    Order.closed 17 u ∈ base :=
  List.mem_append_right _ (List.mem_map_of_mem i)

theorem fromRow : ∀ p ∈ base, Pf branch p 288 := by
  have g := Rejection.atRow Ξ
  have i := Recognize.into (Row.opened Ξ) 7 Recognize.fields
  have h := carry i (Row.header Ξ).2
  have nt := carry i (Row.numeric Ξ).1
  have na := carry i (Row.numeric Ξ).2
  have rr := carry i (Row.details Ξ).path
  have hh := carry i (Row.details Ξ).header
  rw [Line.rename_number] at nt na
  rw [Children.renamePairAt] at rr hh
  have w := Recognize.numbers Ξ
  have supply {p : HF.Formula 17} {d : Nat} (a : Pf (Rejection.tableOf laws) p d)
      (h : d ≤ 288) : Pf branch p 288 := extra _ (pad a h)
  intro p hp
  rcases List.mem_append.mp hp with a | a
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact supply (Rejection.input g) (by decide)
    · exact supply (Rejection.root g).1 (by decide)
    · exact supply (Rejection.root g).2 (by decide)
    · exact supply h (by decide)
    · exact supply nt (by decide)
    · exact supply rr (by decide)
    · exact supply w.header (by decide)
    · exact supply w.tag (by decide)
    · exact supply w.payload (by decide)
    · exact supply w.node (by decide)
    · exact supply w.base (by decide)
    · exact get List.mem_cons_self
    · exact supply na (by decide)
    exact supply hh (by decide)
  obtain ⟨u,j,rfl⟩ := List.mem_map.mp a
  rcases List.mem_cons.mp j with rfl|j
  · exact extra _ (Input.seedFromBook (f:=Atomic.five (site 1) (site 2) (site 3)
      (site 4) (site 5)) g.valid)
  have s := Input.openedAt Ξ _ (List.mem_map_of_mem j)
  rw [Input.liftClosed] at s
  have w := i _ s
  rw [Input.liftClosed] at w
  exact get (.tail _ w)

theorem arithmetic :
    DecoderArithmetic.Commutative.Facts base ∧ Closed base unpair := by
  have i : ∀ p ∈ DecoderArithmetic.Commutative.rowTheory 5, p ∈ Ξ :=
    fun _ j => .tail _ (.tail _ j)
  have F := DecoderArithmetic.Commutative.rowFacts i
  have j : ∀ p ∈ Input.arithmetic 5, p ∈ Ξ :=
    fun _ h => i _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
  obtain ⟨_,sep,_,C⟩ := Input.rowData j
  have e : Force.extend (fun _ => 0) (Input.augmented Ξ) base := by
    intro p hp
    change p ∈ (NumberSetup.seed :: laws).map (Order.closed 5) at hp
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp hp
    rw [Input.liftClosed]
    exact closedIn a
  have B := F.map e
  exact ⟨B, DecoderArithmetic.Unpair.split B.data.basis.env B.data.seed
    (DecoderArithmetic.Values.closedMap e (.tail _ sep))
    (DecoderArithmetic.Unpair.next B.data (C.map e) B.left)⟩

abbrev fork (Γ : List (HF.Formula n)) (z : Fin n) :=
  components (1 : Fin (n+2)) 0 (shiftSlots n 2 z) :: Γ.map (rename (shiftSlots n 2))

theorem into (Γ : List (HF.Formula n)) (z : Fin n) :
    Force.extend (shiftSlots n 2) Γ (fork Γ z) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

abbrev one := fork base 4
abbrev twoL := fork one 1
abbrev threeL := fork twoL 1
abbrev fourR := fork threeL 4
abbrev allRows := fork fourR 1

def goal (ρ : Fin 17 → Fin n) :=
  HF.Formula.imp ((Recognize.rejectAt (ρ 12)).imp .bot) (rename ρ (Children.bindSlots 4 parsed))

theorem goalSize (ρ : Fin 17 → Fin n) : price (goal ρ)+64 ≤ Strong.K := by
  have h := Rejection.searchSmall
  have t := parsedDepth
  change price (.imp ((Recognize.rejectAt (ρ 12)).imp .bot)
    (rename ρ (telescope 17 4 parsed)))+64 ≤ Strong.K
  simp only [price,depth,Recognize.rejectAt,depth_rename,Prepared.telescopeDepth,Strong.K]
  omega

abbrev B := 2^244
theorem split (ρ : Fin 17 → Fin n) (a : Closed Γ unpair) (h : Pf Γ (number z) 512)
    (t : Pf (fork Γ z) (goal (shiftSlots n 2 ∘ ρ)) (B+d)) :
    Pf Γ (goal ρ) (B+(d+99)) := by
  have l := DecoderArithmetic.eliminate (u:=ex (ex (components 1 0 2))) a
    (by decide +kernel) (pad h (by decide))
  rw [Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at l
  let g := shiftSlots n 2
  let u := components (1 : Fin (n+2)) 0 (g z)
  have m : Pf Γ (telescope n 2 u) (B+3) := l
  have c : Pf (fork Γ z) (rename g (goal ρ)) (B+d) := by
    simp only [goal,Recognize.rejectAt,rename,Line.rename_comp]
    exact t
  have b : price (telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit z)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (Prepared.openBlock m c b (goalSize ρ)) (by omega)

theorem parts (Γ : List (HF.Formula n)) (z : Fin n) :
    Pf (fork Γ z) (number 1) 24 ∧ Pf (fork Γ z) (number 0) 48 ∧
    Pf (fork Γ z) (pairF 1 0 (shiftSlots n 2 z)) 48 := by
  have a : Pf (fork Γ z) (components 1 0 (shiftSlots n 2 z)) 0 := get List.mem_cons_self
  have b : price (components (1 : Fin (n+2)) 0 (shiftSlots n 2 z)) ≤ Strong.K := by
    have h := DecoderArithmetic.Unpair.hitDepth z
    rw [DecoderArithmetic.Unpair.hit,depth_ex,depth_ex] at h
    exact fit (by change depth (components 1 0 z.succ.succ) ≤ 4000; omega)
  have r : price (andF (number (0 : Fin (n+2))) (pairF 1 0 (shiftSlots n 2 z))) ≤ Strong.K := by
    rw [price,components,depth_and] at b
    unfold price
    omega
  exact ⟨a.left b,(a.right b).left r,(a.right b).right r⟩

abbrev lastMap := shiftSlots 25 2 ∘ shiftSlots 23 2 ∘ shiftSlots 21 2 ∘
  shiftSlots 19 2 ∘ shiftSlots 17 2

theorem assemble (w : Pf allRows (goal lastMap) B) : Needed := by
  have a := arithmetic.2
  have b := DecoderArithmetic.Closed.map a (into base 4)
  have c := DecoderArithmetic.Closed.map b (into one 1)
  have d := DecoderArithmetic.Closed.map c (into twoL 1)
  have e := DecoderArithmetic.Closed.map d (into threeL 4)
  have nv : Pf base (number 4) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
  have nr := numMap (into twoL 1) (numMap (into one 1) (parts base 4).2.1)
  have t : Pf base (goal id) (B+495) := by
    apply split (d:=396) id a nv
    apply split (d:=297) _ b (pad (parts base 4).1 (by decide))
    apply split (d:=198) _ c (pad (parts one 1).1 (by decide))
    apply split (d:=99) _ d (pad nr (by decide))
    exact split (d:=0) _ e (pad (parts threeL 4).1 (by decide)) w
  have h := t.supplyAll le_rfl fromRow
  rw [goal,renameId] at h
  exact pad (ap h (extra _ (Recognize.noReject Ξ))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end

/-! # Writing both compiled 'follows' edges at a tag-28 parent -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_pair
  Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (components unpair Closed)
open Prepared (telescope shiftSlots)
open Definable (pairAt reach head follows)
open Recognize (site shape)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b c i j x y z t h k v l r : Fin n}

open DecoderArithmetic (Build done Trace choose)
open Definable (Formula Term edge)

private theorem left (u : Build Γ p Strong.K d) (b : depth q ≤ 2000) :
    Build Γ (orF p q) Strong.K (d+13) := by
  intro h
  have w : price p ≤ Strong.K := by
    change price (.imp (.imp p .bot) q) ≤ Strong.K at h
    rw [price,depth,depth] at h
    unfold price
    omega
  let no := p.imp .bot
  have l : Pf (no :: Γ) no 0 := get List.mem_cons_self
  have t := extra (q.imp .bot) (ap l (extra no (u w)))
  apply t.impI.classical.impI.enlarge _ (by omega)
  change price (.imp (.imp p .bot) q) ≤ Strong.K at h
  simp only [no,price,depth,Strong.K] at h w ⊢
  omega

private theorem right (u : Build Γ q Strong.K d) : Build Γ (orF p q) Strong.K (d+2) := by
  intro h
  have w : price q ≤ Strong.K := by
    change price (.imp (.imp p .bot) q) ≤ Strong.K at h
    rw [price,depth] at h
    unfold price
    omega
  exact (extra (p.imp .bot) (u w)).impI.enlarge (max_le le_rfl h) le_rfl

private theorem eitherSide (ρ : Fin 7 → Fin n) (E : Order.EqEnv Γ)
    (i : ρ 6 = ρ 1 ∨ ρ 6 = ρ 0) :
    Build Γ ((Formula.or (.eq (.var 1) (.var 6)) (.eq (.var 0) (.var 6))).compile ρ)
      Strong.K 145 := by
  have refl (x : Fin n) : Pf Γ (.eq x x) 96 := pad (Order.AtRank.refl (by decide) E x) (by decide)
  have eq : Trace Γ ρ Strong.K 96 (.var 6) (ρ 6) := .var 6 (refl _)
  rw [Formula.compile]
  rcases i with i | i
  · have a : Trace Γ ρ Strong.K 96 (.var 1) (ρ 6) := .var 1 (by rw [i]; exact refl _)
    exact left (a.equal eq) (of_decide_eq_true rfl)
  have a : Trace Γ ρ Strong.K 96 (.var 0) (ρ 6) := .var 0 (by rw [i]; exact refl _)
  intro sm
  exact pad (right (a.equal eq) sm) (by decide)

private theorem edgeProof (E : Order.EqEnv Γ) {σ : Fin 5 → Fin n}
    (i : σ 4 = l ∨ σ 4 = r) (a : Pf Γ (number l) 24) (b : Pf Γ (number r) 48)
    (p : Pf Γ (pairF l r (σ 0)) 48)
    (m : Pf Γ (.eq z (σ 1)) 5) (f : Pf Γ (numeralF z 28) 96) :
    Build Γ ((edge 1 0 4).compile σ) Strong.K 302 := by
  let η : Fin 6 → Fin n := Fin.cases l σ
  let ρ : Fin 7 → Fin n := Fin.cases r η
  have refl (x : Fin n) : Pf Γ (.eq x x) 96 := pad (Order.AtRank.refl (by decide) E x) (by decide)
  have t : Trace Γ ρ Strong.K 96 (.var 2) (σ 0) := .var 2 (refl _)
  have s : Trace Γ ρ Strong.K 96 (.pair (.var 1) (.var 0)) (σ 0) :=
    .pair (.var 1 (refl l)) (.var 0 (refl r)) (pad p (by decide))
  have u : Trace Γ ρ Strong.K 96 (.var 3) z := .var 3 (pad m (by decide))
  have v : Trace Γ ρ Strong.K 96 (.lit 28) z := .lit 28 f
  unfold edge
  rw [Formula.compile]
  intro sm
  refine right (choose (e:=264) σ a (choose (e:=228) η b ?_)) sm
  · rw [Formula.compile]
    have d := depth_rename ρ ((Formula.and (.eq (.var 3) (.lit 31)) (.eq (.var 0) (.var 6))).compile (id : Fin 7 → Fin 7))
    rw [Children.renameFormula,Function.comp_id] at d
    exact (t.equal s).and (left ((u.equal v).and (eitherSide ρ E i)) (d.le.trans (by decide +kernel)))

def link (x y : Fin n) := pairAt (follows 0 1) x y

theorem linkSmall (t y : Fin n) : depth (link t y) ≤ 800 := by
  have h := depth_rename (two t y) (link (0 : Fin 2) 1)
  rw [link,Children.renamePairAt] at h
  exact h.le.trans (by decide +kernel)

theorem edgeAt (E : Order.EqEnv Γ) (i : y = l ∨ y = r)
    (nh : Pf Γ (number h) 96) (nk : Pf Γ (number k) 96) (nv : Pf Γ (number v) 96)
    (s : Pf Γ (shape t h k v) 96) (a : Pf Γ (number l) 24) (b : Pf Γ (number r) 48)
    (p : Pf Γ (pairF l r v) 48) (m : Pf Γ (.eq z k) 5) (f : Pf Γ (numeralF z 28) 96) :
    Pf Γ (link t y) 434 := by
  let σ := two t y
  let η : Fin 3 → Fin n := Fin.cases h σ
  let τ : Fin 4 → Fin n := Fin.cases k η
  let ν : Fin 5 → Fin n := Fin.cases v τ
  have g := edgeProof (σ:=ν) E i a b p m f
  have u : Build Γ (link t y) Strong.K 434 := by
    unfold link pairAt follows
    refine choose (e:=398) σ nh (choose (e:=362) η nk (choose (e:=326) τ nv ?_))
    rw [Formula.compile]
    exact (done s).and g
  exact u (fit ((linkSmall t y).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end
