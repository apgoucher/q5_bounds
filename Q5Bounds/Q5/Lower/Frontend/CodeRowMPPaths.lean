import Q5Bounds.Q5.Lower.Frontend.CodeRowMPSplit

/-! # Assembling the two children and the numerical implication

The last ten slots opened, newest first, are C,s,q,G,B,j,p,H,r,l.
Use the direct pair traces J(s,C)=G and J(G,q)=r for the second
header. The report detects a failed implication after both headers
have been read. The conclusion retains the original root, at slot 17.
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

open Row.Rejection (Expand)
open MatrixEval.RejectPath
open DecoderArithmetic (Build done)
open Recognize (child)
open private Recognize.putFive from Q5Bounds.Q5.Lower.Frontend.CodeRecognizeChild

def alarm (z : Fin n) := rename (fun _ => z) (Line.searchF (report badMP))

def Report := Pf (((readImp 24 0 4 20).imp .bot) :: allRows) (alarm 22) (2^241)

def Smaller := ∀ y : Fin 19, y = 1 ∨ y = 0 → Pf one (.mem y 13) (2^230)

def Extend := ∀ y : Fin 19, y = 1 ∨ y = 0 →
    Pf (link 13 y :: HF.Formula.mem y 13 :: one) (pairAt reach 9 y) (2^240)

theorem promote (a : Pf Γ (alarm z) d) : Pf Γ (Recognize.rejectAt z) (d+1377) := by
  have w : Expand badMP badRule 15 :=
    (Expand.left badMP badUnary).chain (Expand.right badTag _)
  have t : Expand badMP badLine 28 := w.chain (Expand.left badRule badLogic)
  have c : Expand badMP unannotated 41 := t.chain (Expand.left badLine badVacuity)
  have v := (c.inReport.chain Rejection.outer).search.reindex (fun _ => z)
  exact v.use a (by rw [depth_rename]; exact Rejection.searchSmall)

private theorem linkAt {y : Fin 19} (i : y = 1 ∨ y = 0) : Pf one (link 13 y) 434 := by
  have k := into base 4
  have E := (arithmetic.1.map k).data.basis.env.toEqEnv
  have nh : Pf base (number 6) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ List.mem_cons_self))))))
  have nk : Pf base (number 5) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ List.mem_cons_self)))))))
  have nv : Pf base (number 4) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))
  have s : Pf base (shape 11 6 5 4) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))
  have z : Pf base (numeralF 3 28) 96 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))))
  have e : Pf base (.eq 5 3) 0 := get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))
  have a := carry k s
  have b := carry k z
  rw [Rejection.renameShape] at a
  rw [Line.rename_num] at b
  obtain ⟨l,r,p⟩ := parts base 4
  have eq : Pf one (.eq 7 5) 0 := carry k e
  exact edgeAt (z:=5) (t:=13) E i (numMap k nh) (numMap k nk) (numMap k nv)
    a l r p (Order.AtRank.symm (by decide) E eq) b

theorem path (S : Smaller) (X : Extend) (y : Fin 19) (i : y = 1 ∨ y = 0) :
    Pf one (pairAt reach 9 y) (2^241) := by
  have a := (X y i).inlineProof (extra _ (linkAt i))
  exact pad (a.inlineProof (S y i)) (by decide)

theorem pairMap (k : Force.extend f Γ Δ) (a : Pf Γ (pairF x y z) d) :
    Pf Δ (pairF (f x) (f y) (f z)) d := by
  have b := carry k a
  rwa [Line.rename_pair] at b

theorem headAt {u : Fin n} (E : Order.EqEnv Γ)
    (a : Pf Γ (number j) 24) (b : Pf Γ (number v) 48)
    (l : Pf Γ (pairF j x u) 48) (r : Pf Γ (pairF u v y) 48) :
    Pf Γ (pairAt head y x) 300 := by
  have refl (z : Fin n) : Pf Γ (.eq z z) 48 :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have h := DecoderArithmetic.header refl (pad a (by decide)) b l r
  have t := depth_rename (two y x) (pairAt head (0 : Fin 2) 1)
  rw [Children.renamePairAt] at t
  exact h (fit (t.le.trans (by decide +kernel)))

end Q5Bounds.Frontend.SetProof.Row.MP.Witness
end
