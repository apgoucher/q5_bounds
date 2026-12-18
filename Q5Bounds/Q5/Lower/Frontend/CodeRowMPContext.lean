import Q5Bounds.Q5.Lower.Frontend.CodeRowMPHistory

/-! # Recovering the registered induction and the number comparison from the row -/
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

open DecoderArithmetic
open DecoderLookup (mpTest)
open Q5Bounds.Choice.SetForcing
open private Input.closedPart from Q5Bounds.Q5.Lower.Frontend.CodeRowInputBook
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

structure Context (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  facts : Commutative.Facts Γ
  paid : Order.closed n (RawSeparate.sepF mpTest) ∈ Γ
  reg : Pf Γ (rename (fun _ => U) Line.regionF) 168
  laws : ∀ p ∈ MP.laws, Order.closed n p ∈ Γ

theorem Context.map (A : Context Γ U) (i : Force.extend f Γ Δ) : Context Δ (f U) := by
  have b := carry i A.reg
  rw [Line.rename_comp] at b
  exact ⟨A.facts.map i, Values.closedMap i A.paid,b,fun p h => Values.closedMap i (A.laws p h)⟩

theorem Context.env (A : Context Γ U) : Order.EqEnv Γ :=
  A.facts.data.basis.env.toEqEnv

private theorem region {r : Fin 5 → Fin n} (h : Pf Γ (rename r Line.bookF) 0) :
    Pf Γ (rename (fun _ => r 1) Line.regionF) 168 := by
  have b : depth (rename r Line.bookF) ≤ 950 := (depth_rename r _).le.trans Line.book_depth
  unfold Line.bookF at h b
  simp only [Line.rename_and] at h b
  have t := Input.closedPart h b
  rw [Line.rename_comp] at t
  have sz : depth (rename (fun _ => r 1) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and] at t sz
  exact t.left (fit (sz.trans (by decide)))

abbrev prepared := Order.closed 21 NumberSetup.seed :: opened

theorem frame : Children.Frame opened shifted := by
  have t := Rejection.atRow (Rejection.rowOf laws)
  have i : Force.extend id (Rejection.tableOf laws) branch :=
    Force.addContext _ _
  exact (t.map i).map (Recognize.into branch 4 parsed)

theorem liftLaw {u : HF.Formula 0} (k : u ∈ laws) : Order.closed 21 u ∈ opened := by
  have a := Input.openedAt (Rejection.rowOf laws) _ (List.mem_map_of_mem k)
  rw [Input.liftClosed] at a
  have b := Recognize.into (Row.opened (Rejection.rowOf laws)) 7 Recognize.fields _ a
  rw [Input.liftClosed] at b
  exact Values.closedMap (Recognize.into branch 4 parsed) (.tail _ b)

theorem actual : Context prepared (shifted 2) := by
  have a := Commutative.rowFacts (Ξ:=Commutative.rowTheory 5) (fun _ k => k)
  have b : Commutative.Facts prepared := by
    apply a.map (f:=fun _ => 0)
    intro p hp
    change p ∈ (NumberSetup.seed :: Rejection.arithmeticLaws).map (Order.closed 5) at hp
    obtain ⟨u,j,rfl⟩ := List.mem_map.mp hp
    rw [Input.liftClosed]
    rcases List.mem_cons.mp j with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (liftLaw (.tail _ (.tail _ j)))
  refine ⟨b,.tail _ (liftLaw List.mem_cons_self),?_,fun _ h => .tail _ (liftLaw h)⟩
  exact extra _ (region (r:=Atomic.five (shifted 1) (shifted 2) (shifted 3)
    (shifted 4) (shifted 5)) frame.valid)

theorem paySeed {p : HF.Formula 21} (h : Pf prepared p d) : Pf opened p (288+d) := by
  exact h.inlineProof (Input.seedFromBook (f:=Atomic.five (shifted 1) (shifted 2)
    (shifted 3) (shifted 4) (shifted 5)) frame.valid)

theorem numMap (i : Force.extend f Γ Δ) (t : Pf Γ (number a) d) :
    Pf Δ (number (f a)) d := by
  have h := carry i t
  rwa [Line.rename_number] at h

theorem Context.trans (A : Context Γ U)
    (nb : Pf Γ (number b) 512) (nc : Pf Γ (number c) 512)
    (l : Pf Γ (.mem a b) d) (r : Pf Γ (.mem b c) e) :
    Pf Γ (.mem a c) (d+e+67000) := by
  let i := Force.addContext Γ (number b)
  let j := Force.addContext (number b :: Γ) (number c)
  let k := Force.addContext (number c :: number b :: Γ) (.mem a b)
  let u := Force.addContext (.mem a b :: number c :: number b :: Γ) (.mem b c)
  have t := A.facts.map (Force.comp i (Force.comp j (Force.comp k u)))
  have w := Difference.trans (x:=a) (y:=b) (z:=c) t.data t.difference
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have v := w.enlarge (show AddSeed.K ≤ K from by decide) le_rfl
  exact pad ((((v.inlineProof (extra _ (extra _ (extra _ r)))).inlineProof
    (extra _ (extra _ l))).inlineProof (extra _ nc)).inlineProof nb) (by omega)

theorem Context.restrict (A : Context Γ U) (nb : Pf Γ (number b) 512)
    (nc : Pf Γ (number c) 512) (l : Pf Γ (.mem b c) d) (H : Pf Γ (hist U D g c) e) :
    Pf Γ (hist U D g b) (d+e+67020) := by
  let w := HF.Formula.mem 0 b.succ
  have f := bind Γ w
  have v := (A.map f).trans (numMap f nb) (numMap f nc)
    (a:=0) (get (d:=0) List.mem_cons_self) (Strong.raise w l)
  have h := Strong.raise w H
  rw [histMap] at h
  have r := atPoint h v
  apply r.impI.allI.enlarge
  · simp only [price,depth,pointDepth,w]
    decide
  · omega

end Q5Bounds.Frontend.SetProof.Row.MP
end

/-! # The right child's history is sufficient for modus ponens -/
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

/-- The tag inversion required of the numerical parser, independent of Sat. -/
def Invert : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D c b a g s : Fin n},
  Context Γ U → Pf Γ (number c) 512 → Pf Γ (number b) 512 → Pf Γ (number a) 512 →
  Pf Γ (readImp D c b a) 96 → Pf Γ (step U D g c s) 24 →
    Pf Γ (.mem b c) (2^227) ∧ Pf Γ (.mem a c) (2^227) ∧
    Pf Γ ((entry g b s).imp (entry g a s)) (2^227)

/-- Replacing the witness in the left child's final step. -/
def Replace : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D g h i x : Fin n},
  Context Γ U → Pf Γ (number i) 512 →
  Pf Γ (hist U D g i) (2^228) → Pf Γ (hist U D h i) 24 →
  Pf Γ (step U D h i x) 24 → Pf Γ (step U D g i x) (2^240)

theorem earlier (law : Replace) (A : Context Γ U) (ni : Pf Γ (number i) 512)
    (H : Pf Γ (hist U D g i) (2^228)) (t : Pf Γ (sat U D i s) 0) :
    Pf Γ (step U D g i s) (2^240+48) := by
  apply obtainStep (q:=step U D g i s) (e:=2^240) t ((stepDepth ..).le.trans (by decide))
  intro m Δ f v h K w
  have g' := carry v H
  rw [histMap] at g'
  rw [stepMap]
  exact law (A.map v) (numMap v ni) g' K w

theorem applyRight (law : Replace) (inv : Invert) (A : Context Γ U)
    (nc : Pf Γ (number c) 512) (nb : Pf Γ (number b) 512) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (readImp D c b a) 96)
    (H : Pf Γ (hist U D g c) 24) (v : Pf Γ (step U D g c s) 24)
    (l : Pf Γ (sat U D b s) 0) : Pf Γ (sat U D a s) (2^241) := by
  obtain ⟨bc,ac,imp⟩ := inv A nc nb na tag v
  have bHist := pad (e:=2^228) (A.restrict nb nc bc H) (by decide)
  have aHist := A.restrict na nc ac H
  have bv := earlier law A nb bHist l
  have be := write (atPoint H bc) bv
  have ae := ap imp be
  exact pad (emit aHist (read (atPoint H ac) ae)) (by decide)

theorem applyBoth (law : Replace) (inv : Invert) (A : Context Γ U)
    (nc : Pf Γ (number c) 512) (nb : Pf Γ (number b) 512) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (readImp D c b a) 96) (r : Pf Γ (sat U D c s) 0)
    (l : Pf Γ (sat U D b s) 0) : Pf Γ (sat U D a s) (2^241+48) := by
  apply obtainStep (q:=sat U D a s) (e:=2^241) r ((satDepth ..).le.trans (by decide))
  intro m Δ f v g H w
  have tg := carry v tag
  rw [readImp,Line.rename_comp,Decoder.four_map] at tg
  have t := carry v l
  rw [satMap] at t ⊢
  exact applyRight law inv (A.map v) (numMap v nc) (numMap v nb) (numMap v na) tg H w t

theorem imply (law : Replace) (inv : Invert) (A : Context Γ U)
    (nc : Pf Γ (number c) 512) (nb : Pf Γ (number b) 512) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (readImp D c b a) 96) (s : Fin n) :
    Pf Γ (arrow U D c b a s) (2^241+52) := by
  let i := Force.addContext Γ (sat U D c s)
  let j := Force.addContext (sat U D c s :: Γ) (sat U D b s)
  have v := Force.comp i j
  have k := applyBoth (s:=s) law inv (A.map v) (extra _ (extra _ nc)) (extra _ (extra _ nb))
    (extra _ (extra _ na)) (extra _ (extra _ tag))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  simp only [arrow,satAt]
  apply k.impI.impI.enlarge
  · simp only [price,depth,satDepth]
    decide
  · decide

theorem logical (law : Replace) (inv : Invert) : Logical := by
  obtain ⟨b,c,a,r⟩ := atNode
  exact pad (paySeed (imply law inv actual (extra _ c) (extra _ b) (extra _ a)
    (extra _ r) 13)) (by decide)

theorem viaHistories (p : Needed) (law : Replace) (inv : Invert) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  fromLogical p (logical law inv)

end Q5Bounds.Frontend.SetProof.Row.MP
end

/-! # Paying for history agreement with the single registered induction -/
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

open DecoderLookup (mpTest mpAssoc mpDist mpDepth)
open Strong (test before agrees agreementShape agreementAt Progressive Cases)
variable {σ : Fin 4 → Fin n}

def ringAt (i : Fin n) :=
  andF (rename (fun _ => i) mpAssoc) (rename (fun _ => i) mpDist)

theorem ringDepth (i : Fin n) : depth (ringAt i) = 143 := by
  rw [ringAt,depth_and,depth_rename,depth_rename]
  decide +kernel

def prefixAt (σ : Fin 4 → Fin n) (i : Fin n) := test (before agrees) σ i

theorem prefixDepth (σ : Fin 4 → Fin n) (i : Fin n) : depth (prefixAt σ i) = 32 := by
  rw [prefixAt,test,depth_rename,agreementShape]
  decide +kernel

theorem combined (σ : Fin 4 → Fin n) (i : Fin n) :
    test mpTest σ i = andF (ringAt i) (andF (number i) (prefixAt σ i)) := by
  simp only [test,mpTest,Line.rename_and,Line.rename_comp,Line.rename_number,ringAt,
    prefixAt,agreementShape]
  rfl

/-- The two arithmetic obligations involve no graph of truth values. -/
structure Arithmetic : Prop where
  zero : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U i : Fin n}, Context Γ U →
    Pf Γ (empty i) 24 → Pf Γ (number i) 512 → Pf Γ (ringAt i) (2^227)
  next : ∀ {n : Nat} {Γ : List (HF.Formula n)} {U i j : Fin n}, Context Γ U →
    Pf Γ (successor i j) 24 → Pf Γ (number i) 512 → Pf Γ (number j) 512 →
    Pf Γ (ringAt i) 75 → Pf Γ (ringAt j) (2^227)

theorem project (u : Pf Γ (test mpTest σ i) d) :
    Pf Γ (ringAt i) (d+24) ∧ Pf Γ (prefixAt σ i) (d+48) := by
  have z : depth (test mpTest σ i) = 145 := by rw [test,depth_rename,mpDepth]
  rw [combined] at z u
  have h := fit (z.le.trans (by decide))
  exact ⟨u.left h,(u.right h).right (fit (by rw [depth_and] at z; omega))⟩

theorem combine (u : Pf Γ (ringAt i) (2^227)) (v : Pf Γ (number i) 512)
    (w : Pf Γ (prefixAt σ i) (2^229)) : Pf Γ (test mpTest σ i) (2^230) := by
  rw [combined]
  have a := v.andI w (fit (by rw [depth_and,prefixDepth,DecoderLookup.numberDepth]; decide))
  exact pad (u.andI a (fit (by rw [depth_and,ringDepth,depth_and,prefixDepth,
    DecoderLookup.numberDepth]; decide))) (by decide)

theorem joint (arith : Arithmetic) (A : Context Γ U)
    (p : Progressive Γ agrees σ (2^227)) : Cases Γ mpTest σ (2^230) := by
  have t := p.cases A.env (by rw [agreementShape]; decide +kernel)
  refine ⟨mpDepth.le.trans (by decide),?_,?_⟩
  · intro m Δ f b i z ni
    exact combine (arith.zero (A.map b) z ni) ni (pad (t.zero b z ni) (by decide))
  · intro m Δ f b i j s ni nj ih
    obtain ⟨u,v⟩ := project ih
    let k := Force.addContext Δ (prefixAt (f ∘ σ) i)
    have c := t.step (Force.comp b k) (extra _ s) (extra _ ni) (extra _ nj)
      (get List.mem_cons_self)
    exact combine (arith.next (A.map b) s ni nj u) nj (pad (c.inlineProof v) (by decide))

theorem induct (arith : Arithmetic) (A : Context Γ U)
    (p : Progressive Γ agrees σ (2^227)) (ni : Pf Γ (number i) 512) :
    Pf Γ (prefixAt σ i) (2^231) := by
  have t := joint arith A p
  suffices u : Pf Γ (test mpTest σ i) (max (2^230+648) 168 + 200) from
    pad (project u).2 (by decide)
  apply Strong.withDomain (d:=2^230+648) A.reg (by rw [test,depth_rename,mpDepth]; decide)
  intro m Δ f ext X w
  rw [Strong.renameTest]
  exact (t.map ext).induct w (DecoderArithmetic.Values.closedMap ext A.paid) (numMap ext ni)

end Q5Bounds.Frontend.SetProof.Row.MP
end
