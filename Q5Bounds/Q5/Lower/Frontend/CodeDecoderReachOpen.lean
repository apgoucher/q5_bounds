import Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachCert
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # Arithmetic witness selection at arbitrary internal numbers

Starting from r, first take an upper bound l and next a common
multiple M for that bound. Open the product with quotient one at
M and r, producing d. The arithmetic cancellation law is now
specialized to exactly these four slots. Applying the path
certificate lets us close d, M and l in reverse order. The final
universal introduction takes place inside the set calculus.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (numeralF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula addr mult marked follows reach pairAt)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

private def takeBound : HF.Formula 2 := andF (number 0) (bound 1 0)
private def takeCommon : HF.Formula 3 := andF (number 0) (multiple 1 0)
private def takeProduct : HF.Formula 4 := andF (number 0) (output 3 1 0)

def laws : List (HF.Formula 0) := HF.Formula.all (.eq 0 0) :: arithmetic
private def atRoot := number 0 :: laws.map (rename Fin.succ)
private def atBound := takeBound :: atRoot.map (rename Fin.succ)
private def atCommon := takeCommon :: atBound.map (rename Fin.succ)
private def atProduct := takeProduct :: atCommon.map (rename Fin.succ)

private theorem boundMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (bound x y) = bound (f x) (f y) := by
  rw [bound,Children.renameFormula,SetArithmetic.two_map,bound]

private theorem multipleMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (multiple x y) = multiple (f x) (f y) := by
  rw [multiple,Children.renameFormula,SetArithmetic.two_map,multiple]

private theorem outputMap (f : Fin n → Fin m) (r M d : Fin n) :
    rename f (output r M d) = output (f r) (f M) (f d) := by
  simp only [output,Line.rename_ex,Line.rename_and,Line.rename_num,
    factor,Line.rename_number,product,Children.renameFormula,Decoder.four_map]
  rfl

private theorem numSize (i : Fin n) : depth (number i) ≤ 100 := by
  have t := depth_rename (fun _ => i) (number (0 : Fin 1))
  rw [Line.rename_number] at t
  exact t.le.trans (by decide +kernel)

private theorem boundSize : depth takeBound ≤ 2100 := by
  have t := depth_rename (two (2 : Fin 4) 3) (bound (1 : Fin 2) 0)
  rw [boundMap] at t
  change depth (bound (3 : Fin 4) 2) = _ at t
  have s := rowSize
  rw [row,depth_and,depth_and,point,depth_and] at s
  have a := numSize (0 : Fin 2)
  rw [takeBound,depth_and,← t]
  omega

private theorem commonSize : depth takeCommon ≤ 2100 := by
  have t := depth_rename (Prepared.shiftSlots 3 1) (multiple (1 : Fin 3) 0)
  rw [multipleMap] at t
  change depth (multiple (2 : Fin 4) 1) = _ at t
  have s := rowSize
  rw [row,depth_and] at s
  have a := numSize (0 : Fin 3)
  rw [takeCommon,depth_and,← t]
  omega

private theorem productSize : depth takeProduct ≤ 2100 := by
  have t := outputSize
  have a := numSize (0 : Fin 4)
  rw [takeProduct,depth_and]
  omega

private theorem openCost (h : depth p ≤ 2100) : price p ≤ cap := by unfold price cap; omega

private theorem instanceAt {u : HF.Formula (n+1)} (q : HF.Formula (n+1))
    (h : D Γ (.all u) d) (b : depth (.all u) ≤ 2200) :
    D (q :: Γ.map (rename Fin.succ)) u (d+2) :=
  push _ (h.fresh.enlarge (max_le le_rfl (by unfold price cap; omega)) le_rfl)

private theorem limitAt : D atRoot (ex takeBound) 3 := by
  have a : D laws limit 0 := ax (.tail _ List.mem_cons_self)
  have sm : depth limit ≤ 2200 := by
    have t := boundSize
    have x := numSize (0 : Fin 1)
    rw [limit,depth,depth,depth_ex]
    unfold takeBound at t
    omega
  exact ap (instanceAt (number 0) a sm) (ax List.mem_cons_self)

private theorem commonAt : D atBound (ex takeCommon) 25 := by
  have a : D laws common 0 := ax (.tail _ (.tail _ List.mem_cons_self))
  have p : D atBound takeBound 0 := ax List.mem_cons_self
  have u : D atRoot (.all (.imp (number 0) (ex takeCommon))) 0 := by
    have b := next (number 0) a
    simp only [common,rename,Line.rename_ex,Line.rename_and,Line.rename_number,multipleMap] at b
    exact b
  have sm : depth (.all (.imp (number (0 : Fin 2)) (ex takeCommon))) ≤ 2200 := by
    have t := commonSize
    have x := numSize (0 : Fin 2)
    rw [depth,depth,depth_ex]
    omega
  exact ap (instanceAt takeBound u sm) (p.left (openCost boundSize))

private theorem productAt : D atCommon (ex takeProduct) 25 := by
  have a : D laws unit 0 := ax (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t := productSize
  have sm : depth (.all (.imp (number (2 : Fin 3)) (.imp (number 0) (ex takeProduct)))) ≤ 2180 := by
    have x := numSize (2 : Fin 3)
    have y := numSize (0 : Fin 3)
    rw [depth,depth,depth,depth_ex]
    omega
  have u : D atBound (.all (.imp (number 2) (.imp (number 0) (ex takeProduct)))) 2 := by
    let f : Fin 1 → Fin 2 := Fin.succ
    have eq : rename f (.all (.imp (number 1) (.imp (number 0)
        (ex (andF (number 0) (output 2 1 0)))))) =
        .all (.imp (number 2) (.imp (number 0) (ex takeProduct))) := by
      simp only [rename,Line.rename_ex,Line.rename_and,Line.rename_number,outputMap]
      rfl
    have ss : depth unit ≤ 2200 := by
      rw [← eq,depth_rename] at sm
      rw [unit,depth]
      omega
    have b := instanceAt (number 0) a ss
    rw [← eq]
    exact next takeBound b
  have f := instanceAt takeCommon u (sm.trans (by decide))
  have x : D atRoot (number 0) 0 := ax List.mem_cons_self
  have y : D atCommon (number 2) 0 := next takeCommon (next takeBound x)
  have g : D atCommon takeCommon 0 := ax List.mem_cons_self
  exact ap (ap f y) (g.left (openCost commonSize))

private theorem addOne {k : Nat} (a : depth p ≤ 2060) (b : depth q ≤ k)
    (lo : 2060 ≤ k) : depth (p.imp q) ≤ k+1 := by
  rw [depth]
  omega

private theorem cancelSize : depth cancelAt ≤ 2100 := by
  have h := rowSize
  rw [row,depth_and,depth_and,point,depth_and] at h
  have a : depth (bound (3 : Fin 4) 2) ≤ 2060 := by omega
  have b : depth (multiple (2 : Fin 4) 1) ≤ 2060 := by omega
  have num (i : Fin 4) : depth (number i) ≤ 2060 := (numSize i).trans (by decide)
  have t := addOne outputSize uniqueSize (by decide)
  have u := addOne a (addOne b t (by decide)) (by decide)
  have v := addOne (num 1) (addOne (num 0) u (by decide)) (by decide)
  exact (addOne (num 3) (addOne (num 2) v (by decide)) (by decide)).trans (by decide)

private theorem four {u : HF.Formula 4}
    (t : D laws (.all (.all (.all (.all u)))) 0) (s : depth u ≤ 2100) :
    D atProduct u 8 := by
  have a := instanceAt (number 0) t (by simp only [depth]; omega)
  have b := instanceAt takeBound a (by simp only [depth]; omega)
  have c := instanceAt takeCommon b (by simp only [depth]; omega)
  exact instanceAt takeProduct c (by simp only [depth]; omega)

private theorem here : D atProduct row 512 := by
  have f : D laws (.all (.eq 0 0)) 0 := ax List.mem_cons_self
  have r : D atRoot (number 0) 0 := ax List.mem_cons_self
  have l : D atBound takeBound 0 := ax List.mem_cons_self
  have m : D atCommon takeCommon 0 := ax List.mem_cons_self
  have v : D atProduct takeProduct 0 := ax List.mem_cons_self
  have c : D laws cancel 0 :=
    ax (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have a := openCost boundSize
  have b := openCost commonSize
  have g := openCost productSize
  have ba := next takeProduct (next takeCommon (l.right a))
  have mu := next takeProduct (m.right b)
  rw [boundMap,boundMap] at ba
  rw [multipleMap] at mu
  exact certificate (next takeProduct (next takeCommon (next takeBound (next (number 0) f))))
    (four c cancelSize)
    (pad (next takeProduct (next takeCommon (next takeBound r))) (by decide))
    (pad (next takeProduct (next takeCommon (l.left a))) (by decide))
    (pad (next takeProduct (m.left b)) (by decide)) (pad (v.left g) (by decide))
    (pad ba (by decide)) (pad mu (by decide)) (pad (v.right g) (by decide))

private theorem pack {f u : HF.Formula (n+1)}
    (s : depth (andF (number 0) f) ≤ 2100)
    (h : D Γ (guard f) d) (g : D (andF (number 0) f :: Γ.map (rename Fin.succ)) u e)
    (t : depth u ≤ 2300) : D Γ (guard u) (max d (max 24 e+36)+48) := by
  have a : D (andF (number 0) f :: Γ.map (rename Fin.succ)) (andF (number 0) f) 0 :=
    ax List.mem_cons_self
  have b := a.left (openCost s)
  have x := numSize (0 : Fin (n+1))
  have c : price (andF (number 0) u) ≤ cap := by rw [price,depth_and]; unfold cap; omega
  have v : price (guard u)+64 ≤ cap := by rw [price,guard,depth_ex,depth_and]; unfold cap; omega
  have w : price (guard f)+64 ≤ cap := by rw [price,guard,depth_ex]; unfold cap; omega
  exact h.exE ((b.andI g c).exFresh ((Nat.le_add_right ..).trans v)) w v

private theorem guarded {u : HF.Formula (n+1)} {k : Nat}
    (t : depth u ≤ k) (a : 100 ≤ k) : depth (guard u) ≤ k+10 := by
  have b := numSize (0 : Fin (n+1))
  rw [guard,depth_ex,depth_and]
  omega

private theorem abstractRoot {u : HF.Formula 1}
    (t : D atRoot u 764) (a : depth u ≤ 2300) : D laws (.all (.imp (number 0) u)) 770 := by
  have b := numSize (0 : Fin 1)
  apply t.impI.allI.enlarge _ le_rfl
  simp only [price,depth,cap]
  omega

theorem assemble : D laws reflexive 770 := by
  have t := guarded rowSize (by decide)
  have v := guarded t (by decide)
  have w := guarded v (by decide)
  have a : D atCommon (guard row) 596 :=
    pack (f:=output 3 1 0) productSize productAt here (rowSize.trans (by decide))
  have b : D atBound (guard (guard row)) 680 :=
    pack (f:=multiple 1 0) commonSize commonAt a (t.trans (by decide))
  have c : D atRoot (guard (guard (guard row))) 764 :=
    pack (f:=bound 1 0) boundSize limitAt b (v.trans (by decide))
  rw [exactReach]
  exact abstractRoot c (w.trans (by decide))

/-- Proving the four arithmetic facts in the current context suffices.
The parser already has equality reflexivity. -/
theorem fromProofs {Λ : List (HF.Formula 1)}
    (h : ∀ u ∈ arithmetic, D (Prepared.inputs Λ) (rename Fin.elim0 u) d) :
    D (Prepared.inputs Λ) (rename Fin.elim0 reflexive) (d+770) := by
  apply assemble.supply le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | i
  · exact pad (ax (.tail _ List.mem_cons_self)) (Nat.zero_le _)
  · exact h _ i

theorem closed {Λ : List (HF.Formula 1)}
    (h : ∀ u ∈ arithmetic, rename Fin.elim0 u ∈ Λ) :
    Closed (Prepared.inputs Λ) reflexive :=
  pad (fromProofs (Λ:=Λ) (d:=0) (fun u i => ax (.tail _ (.tail _ (h u i))))) (by decide)

theorem parseFromArithmetic {Λ : List (HF.Formula 1)}
    (h : ∀ u ∈ arithmetic, D (Prepared.inputs Λ) (rename Fin.elim0 u) (2^243))
    (split : Closed (Prepared.inputs Λ) unpair)
    (zero : Closed (Prepared.inputs Λ) origin) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost :=
  parse split (pad (fromProofs h) (by decide)) zero

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Path
end
