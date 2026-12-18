import Q5Bounds.Q5.Lower.Frontend.CodePreparedActive

/-! # An ordinary proof of the forced assertion from its separate stages -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Source.Forcing Source.Forcing.Arithmetic.Test
open Children (D cap)
open Definable (pairAt reach head)
open SetArithmetic (two)
open private Line.rename_and Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Line.renamed Line.terms_depth Line.diagram_depth
  from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Children.witnessDepth from Q5Bounds.Q5.Lower.Frontend.CodeRowActive

def parsed : HF.Formula 4 :=
  andF (VonNeumannArithmetic.number 0) <| andF (VonNeumannArithmetic.number 1) <|
  andF (VonNeumannArithmetic.number 2) <| andF (pairAt reach 0 0) <|
  andF (pairAt head 0 1) <| andF (pairAt Line.requestRoot 3 0) (VonNeumannArithmetic.empty 2)

def records : HF.Formula 7 :=
  andF (rename (three 0 1 3) Line.headerF) <| andF (rename (two 0 2) Line.termsF) <|
  andF (rename (three 0 1 2) Line.diagramF) (rename (fun _ => 0) Line.closedF)

def tables (G : HF.Formula 1) := andF records (rename (fun _ => 0) G)

def inputs (Δ : List (HF.Formula 1)) : List (HF.Formula 1) :=
  Line.acceptable :: HF.Formula.all (.eq 0 0) :: Δ

def numbers (Δ : List (HF.Formula 1)) :=
  parsed :: (inputs Δ).map (rename (shiftSlots 1 3))

def history (Δ : List (HF.Formula 1)) (G : HF.Formula 1) :=
  tables G :: (numbers Δ).map (rename (shiftSlots 4 3))

def response : HF.Formula 7 := rename row Line.Ground.response
def positive : HF.Formula 7 := rename row Line.Ground.positive

abbrev stageCost := 2^245

/-- The rank property G is proved along with the tables, before
the tag-27 implication or the comparison at the root can use it. -/
structure Stages (Δ : List (HF.Formula 1)) (G : HF.Formula 1) : Prop where
  small : depth G ≤ 2^245
  parse : D (inputs Δ) (telescope 1 3 parsed) stageCost
  build : D (numbers Δ) (telescope 4 3 (tables G)) stageCost
  tag : D (history Δ G) (rename (two 0 1) Line.theoryF) stageCost
  comparison : D (response :: history Δ G) positive stageCost

variable {n m d : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula 1)} {G : HF.Formula 1}

private theorem parseBound {a b c d e f g : HF.Formula 4}
    (ha : depth a ≤ 900) (hb : depth b ≤ 900) (hc : depth c ≤ 900)
    (hd : depth d ≤ 900) (he : depth e ≤ 900) (hf : depth f ≤ 900)
    (hg : depth g ≤ 900) :
    depth (andF a (andF b (andF c (andF d (andF e (andF f g)))))) ≤ 2000 := by
  simp only [depth_and]
  omega

private theorem pathBounds :
    depth (pairAt reach (0 : Fin 4) 0) ≤ 900 ∧
    depth (pairAt head (0 : Fin 4) 1) ≤ 900 := by
  have a := Children.witnessDepth (0 : Fin 4) 0 0 0 1 0
  rw [Children.witness,depth_and,depth_and,depth_and,depth_and] at a
  omega

private theorem parsedSize : depth parsed ≤ 2000 := by
  unfold parsed
  exact parseBound (by decide +kernel) (by decide +kernel) (by decide +kernel)
    pathBounds.1 pathBounds.2 (by decide +kernel) (by decide +kernel)

private theorem recordBound {a b c d : HF.Formula 7}
    (ha : depth a ≤ 900) (hb : depth b ≤ 900) (hc : depth c ≤ 900)
    (hd : depth d ≤ 900) : depth (andF a (andF b (andF c d))) ≤ 2000 := by
  simp only [depth_and]
  omega

private theorem recordsSize : depth records ≤ 2000 := by
  have h : depth Line.headerF ≤ 900 := by decide +kernel
  have c : depth Line.closedF ≤ 900 := by decide +kernel
  unfold records
  exact recordBound (Line.renamed (three 0 1 3) h)
    (Line.renamed (two 0 2) Line.terms_depth)
    (Line.renamed (three 0 1 2) Line.diagram_depth) (Line.renamed (fun _ => 0) c)

private theorem tablesSize (sm : depth G ≤ 2^245) : depth (tables G) ≤ 2^245+2048 := by
  have l := recordsSize
  rw [tables,depth_and,depth_rename]
  omega

private theorem room {u : HF.Formula n} (h : depth u ≤ 2^245+2048) : price u+128 ≤ cap :=
  (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24) 128).trans
    (by decide)

private structure Field (Γ : List (HF.Formula n)) (u : HF.Formula n) (d : Nat) : Prop where
  pf : D Γ u d
  bound : price u ≤ cap

private theorem Field.left {u v : HF.Formula n} (h : Field Γ (andF u v) d) :
    Field Γ u (d+24) := by
  have s := h.bound
  rw [price,depth_and] at s
  exact ⟨h.pf.left h.bound,by unfold price; omega⟩

private theorem Field.right {u v : HF.Formula n} (h : Field Γ (andF u v) d) :
    Field Γ v (d+24) := by
  have s := h.bound
  rw [price,depth_and] at s
  exact ⟨h.pf.right h.bound,by unfold price; omega⟩

private theorem Field.pay {u : HF.Formula n} (h : Field Γ u d) (le : d ≤ stageCost) :
    D Γ u stageCost := h.pf.enlarge le_rfl le

private theorem field {u : HF.Formula n} (sm : depth u ≤ 2^245+2048) (i : u ∈ Γ) :
    Field Γ u 0 :=
  ⟨(Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl,(Nat.le_add_right _ 128).trans (room sm)⟩

private theorem numbersAt (Δ : List (HF.Formula 1)) (G : HF.Formula 1) :
    Field (history Δ G) (rename (shiftSlots 4 3) parsed) 0 :=
  field ((depth_rename _ _).le.trans (parsedSize.trans (by decide))) (.tail _ List.mem_cons_self)

private theorem refl (Δ : List (HF.Formula 1)) (G : HF.Formula 1) (i : Fin 7) :
    D (history Δ G) (.eq i i) stageCost := by
  have h : D (history Δ G) (.all (.eq 0 0)) 0 :=
    (Deriv.hyp (.tail _ (.tail _ (.tail _ List.mem_cons_self)))).enlarge (Nat.zero_le _) le_rfl
  exact (h.allE i).enlarge (by decide) (by decide)

private theorem checked (Δ : List (HF.Formula 1)) (G : HF.Formula 1) :
    D (history Δ G) (rename (fun _ => 6) Line.acceptable) stageCost := by
  have h : D (history Δ G)
      (rename (shiftSlots 4 3) (rename (shiftSlots 1 3) Line.acceptable)) stageCost :=
    (Deriv.hyp (.tail _ (.tail _ List.mem_cons_self))).enlarge (Nat.zero_le _) (Nat.zero_le _)
  rw [Line.rename_comp,show shiftSlots 4 3 ∘ shiftSlots 1 3 = (fun _ => 6)
    from funext (Fin.cases rfl fun i => i.elim0)] at h
  exact h

theorem Stages.parts (h : Stages Δ G) : Parts (history Δ G) stageCost := by
  have a := numbersAt Δ G
  simp only [parsed,Line.rename_and,Line.rename_number,Children.renamePairAt] at a
  have b := field (Γ:=history Δ G) (tablesSize h.small) List.mem_cons_self
  unfold tables records at b
  exact ⟨checked Δ G,a.left.pay (by decide),a.right.left.pay (by decide),
    a.right.right.left.pay (by decide),a.right.right.right.left.pay (by decide),
    a.right.right.right.right.left.pay (by decide),a.right.right.right.right.right.left.pay (by decide),
    b.left.left.pay (by decide),b.left.right.left.pay (by decide),
    b.left.right.right.left.pay (by decide),b.left.right.right.right.pay (by decide),
    h.tag,refl Δ G 0,refl Δ G 3⟩

private def six (u : HF.Formula 7) : HF.Formula 1 :=
  .all (.all (.all (.all (.all (.all u)))))

private structure Instance (Γ : List (HF.Formula n)) (σ : Fin m → Fin n)
    (u : HF.Formula m) (d : Nat) : Prop where
  pf : D Γ (rename σ u) d
  sm : depth u ≤ 2^245+2048

private theorem Instance.atSlot {σ : Fin m → Fin n} {u : HF.Formula (m+1)}
    (h : Instance Γ σ (.all u) d) (i : Fin n) :
    Instance Γ (Fin.cases i σ) u (d+2) := by
  have p := h.sm
  rw [depth] at p
  exact ⟨h.pf.specialise i ((Nat.le_add_right _ 128).trans (room h.sm)),by omega⟩

private theorem sixAt {u : HF.Formula 7} {Λ : List (HF.Formula 7)}
    (h : D Λ (rename (fun _ => 6) (six u)) 0)
    (sm : depth (six u) ≤ 2^245+2048) : D Λ u 12 := by
  have a : Instance Λ (fun _ => 6) (six u) 0 := ⟨h,sm⟩
  unfold six at a
  have b := ((((((a.atSlot 5).atSlot 4).atSlot 3).atSlot 2).atSlot 1).atSlot 0).pf
  have eq : (Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4
      (Fin.cases 5 (fun _ => 6)))))) : Fin 7 → Fin 7) = id := by
    funext i
    repeat' first | rfl | exact Fin.elim0 i |
      refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
  rw [eq,renameId] at b
  exact b

private theorem denyAll {a b : HF.Formula 7} {Λ : List (HF.Formula 7)}
    (h : D Λ a (d+269)) (g : D Λ b (d+2))
    (sm : depth (Force.N (six (a.imp (Force.N b)))) ≤ 2^245+2048) :
    D Λ (rename (fun _ => 6) (Force.N (six (a.imp (Force.N b))))) (d+273) := by
  let f := rename (fun _ => (6 : Fin 7)) (six (a.imp (Force.N b)))
  have t : D (f :: Λ) f 0 := (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have l := sm
  rw [Force.N,depth] at l
  have bad := sixAt t (by omega)
  have r := (bad.mp (h.weaken (fun _ i => .tail _ i))).mp (g.weaken (fun _ i => .tail _ i))
  have c : price (f.imp .bot) ≤ cap := by
    unfold f
    rw [price,depth,depth_rename,depth]
    unfold cap
    omega
  exact r.impI.enlarge (max_le (max_le (max_le le_rfl le_rfl) le_rfl) c) (by omega)

private theorem answerSmall : depth answer ≤ 2^245+970 := by
  have h := Row.lineDepth
  rw [Line.Ground.lineF,depth_rename,depth] at h
  have u := Line.ScreenDepth.search_depth MatrixEval.check
  have a := Search.positiveCost
  rw [answer,depth_rename,readout,depth,Line.Ground.positive,depth_rename]
  omega

private theorem sixSmall {a b : HF.Formula 7}
    (h : depth a ≤ 2^245+970) (g : depth b ≤ 2^245+970) :
    depth (Force.N (six (a.imp (Force.N b)))) ≤ 2^245+2048 := by
  simp only [six,depth]
  omega

theorem successSmall : depth success ≤ 2^245+2048 :=
  sixSmall bookSmall answerSmall

private theorem answerOf {u v q : HF.Formula n} (h : D (u :: Γ) v d)
    (eq : q = u.imp v) (sm : depth q ≤ 2^245+970) : D Γ q (d+2) := by
  subst q
  exact h.impI.enlarge (max_le le_rfl (by unfold price cap; omega)) le_rfl

theorem Stages.atRoot (h : Stages Δ G) :
    D (history Δ G) (rename (fun _ => 6) success) (stageCost+273) :=
  denyAll h.parts.root (answerOf h.comparison rfl answerSmall) successSmall

private theorem through {u : HF.Formula 4} {v : HF.Formula 7} {q : HF.Formula 1}
    {Θ : List (HF.Formula 1)}
    (a : D Θ (telescope 1 3 u) stageCost)
    (b : D (u :: Θ.map (rename (shiftSlots 1 3))) (telescope 4 3 v) stageCost)
    (c : D (v :: (u :: Θ.map (rename (shiftSlots 1 3))).map (rename (shiftSlots 4 3)))
      (rename (fun _ => 6) q) (stageCost+273))
    (sa : depth u ≤ 2000) (sb : depth v ≤ 2^245+2048) (sq : depth q ≤ 2^245+2048) :
    D Θ q (2^246) := by
  have e : (fun _ : Fin 1 => (6 : Fin 7)) = shiftSlots 4 3 ∘ shiftSlots 1 3 :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [e,← Line.rename_comp] at c
  have inner := openBlock b c (by rw [price,telescopeDepth]; unfold cap; omega)
    (by rw [price,depth_rename]; unfold cap; omega)
  exact (openBlock a inner (by rw [price,telescopeDepth]; unfold cap; omega)
    (by unfold price cap; omega)).enlarge le_rfl (by decide)

/-- The complete proof to which the lower-height forcing translation applies. -/
theorem Stages.internal (h : Stages Δ G) : D (inputs Δ) success (2^246) :=
  through (u:=parsed) (v:=tables G) (q:=success) h.parse h.build h.atRoot
    parsedSize (tablesSize h.small) successSmall

end Q5Bounds.Frontend.SetProof.Prepared
end
