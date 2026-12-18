import Q5Bounds.Q5.Lower.Frontend.CodePermutationRows
import Q5Bounds.Q5.Lower.Frontend.CodePermutationName

/-! # A condition row has exactly one possible image -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)
variable {τ τ' i i' j j' k a' b' w' y' p' q' : Fin n}

theorem rowMatchDepth (G S v w τ i y a j b : Fin n) :
    depth (rowMatch G S v w τ i y a j b) = 48 := by
  simp only [rowMatch,depth_and,rowDepth,Switch.swapDepth,entryDepth]; rfl

theorem sameIndex (E : EqEnv Γ) (D : Determines Γ .condition T)
    (a : Pf Γ (.eq τ τ') 2048) (b : Pf Γ (.eq i i') 2048)
    (l : Pf Γ (swap T τ i j) 512) (r : Pf Γ (swap T τ' i' j') 512) :
    Pf Γ (.eq j j') (2^200+3) := by
  have c : Pf Γ (swap T τ' i' j) (max 2048 512 + 12200) :=
    changeTwo E (swap (2 : Fin 4) 0 1 3) (by rw [Switch.swapDepth]; decide) (two T j) a b l
  exact cite (Q:=.eq j j') c (by rw [Switch.swapDepth]; decide) (of_decide_eq_true rfl)
    (D (plusHyp Γ (swap T τ' i' j)) (τ:=τ') (i:=i') (j:=j) (k:=j')
      (get List.mem_cons_self) (extra _ r))

open Order.Compose (Hit)
theorem sameRow (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .condition T)
    (L : Pf Γ (layer 4 G v) 1024)
    (h : Pf Γ (rowMatch G T v w τ i y a j b) 0)
    (h' : Pf Γ (rowMatch G T v w' τ' i' y' a' j' b') 0)
    (l : Row Γ v τ i y a p q)
    (r : Row Γ v τ' i' y' a' p' q') : Pf Γ (.eq w w') (2^200+53000) := by
  obtain ⟨tt,ii,yy,aa⟩ := l.compare r E
  have uniq := l.recursiveAt E L
  have hl := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  have hr := Hit.mk h' ((rowMatchDepth ..).le.trans (by decide))
  have bb := matchEntry (x:=a) (x':=a') (y:=b) (z:=b') E uniq
    (pad hl.right.right.right.pf (by decide)) (pad hr.right.right.right.pf (by decide))
    (pad aa (by decide))
  have jj := sameIndex (j:=j) (j':=j') E D tt ii
    (pad hl.right.right.left.pf (by decide)) (pad hr.right.right.left.pf (by decide))
  exact pad (rowsEq E ext hl.right.left.pf hr.right.left.pf
    (pad tt (by decide)) jj (pad yy (by decide)) (pad bb (by decide))) (by decide)

theorem agreeRows (E : EqEnv Γ) (ext : Ext Γ) (D : Determines Γ .condition T)
    (L : Pf Γ (layer 4 G v) 1024)
    (h : Pf Γ (rowMatch G T v w τ i y a j b) 0)
    (h' : Pf Γ (rowMatch G T v w' τ' i' y' a' j' b') 0) :
    Pf Γ (.eq w w') (2^200+54000) := by
  have hl := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  have hr := Hit.mk h' ((rowMatchDepth ..).le.trans (by decide))
  refine pad (openRow (Q:=.eq w w') hl.left.pf (e:=2^200+53500)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k p q l
  have rr : Pf Δ (rowF (f v) (f τ') (f i') (f y') (f a')) 24 := carry k hr.left.pf
  refine pad (openRow (Q:=.eq (f w) (f w')) rr (e:=2^200+53000)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro n Θ g k' p' q' r
  have z := comp k k'
  have old := carry z L
  rw [renLayer] at old
  exact sameRow (E.map z) (ext.map z) (D.map z) old
    (w:=g (f w)) (w':=g (f w')) (j:=g (f j)) (j':=g (f j'))
    (b:=g (f b)) (b':=g (f b')) (carry z h) (carry z h') (l.map k') r
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
