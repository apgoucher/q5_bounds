import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateBinary
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryRead
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite

/-! # Composing truth equations in both directions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Q5Bounds.Choice.Relativize (rel)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi rank)
open Row.Propositional (law)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {p q r : HF.Formula n} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {a b t x y z U D σ : Fin n} {Λ : List (HF.Formula 0)}

theorem toBi (h : Pf Γ (law p q) d) (u : depth p ≤ 2000) (v : depth q ≤ 2000) :
    Bi Γ p q K (d+24) := by
  have m : price (law p q) ≤ K := by simp only [law,price,K,depth_and,depth]; omega
  exact .ofProofs (h.left m) (h.right m)

theorem fromBi (h : Bi Γ p q K d) (u : depth p ≤ 2000) (v : depth q ≤ 2000) :
    Pf Γ (law p q) (d+24) := by
  have sm : price (law p q) ≤ K := by simp only [law,price,K,depth_and,depth]; omega
  have z : rank K p q ≤ K := by simp only [rank,price,depth,K]; omega
  exact pad ((h.forward.enlarge z le_rfl).andI (h.backward.enlarge z le_rfl) sm) (by omega)

theorem bridge (h : Bi Γ p q K d) (i : Bi Γ q r K e) (u : depth p ≤ 2000)
    (v : depth q ≤ 2000) (w : depth r ≤ 2000) :
    Bi Γ p r K (max d e+6) := by
  have first {a b c : HF.Formula n} {l m : Nat}
      (x : Bi Γ a b K l) (y : Bi Γ b c K m)
      (sa : depth a ≤ 2000) (sb : depth b ≤ 2000) (sc : depth c ≤ 2000) :
      Pf Γ (a.imp c) (max l m+6) := by
    have arg : Pf (a :: Γ) a 0 := get List.mem_cons_self
    have mid := (x.push a).use arg (fit (by rw [depth];omega))
    have out := (y.push a).use mid (fit (by rw [depth];omega))
    apply out.impI.enlarge
    · simp only [price,depth,K]; omega
    · omega
  exact .ofProofs (first h i u v w) (pad (first i.symm h.symm w v u) (by omega))

theorem atFalse (A : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number a) 0) (nt : Pf Γ (number t) 0) (nz : Pf Γ (number z) 0)
    (tag : Pf Γ (numeralF t 0) 0) (pair : Pf Γ (pairF t z a) 0)
    (zero : Pf Γ (numeralF z 0) 0) :
    Bi Γ (sat (s 2) (s 3) a σ) .bot K (2^233) := by
  have out := Gate.constant (D:=s 3) false A.basis A.ground
    (pad live (by decide)) (pad num (by decide)) (pad nt (by decide)) (pad nz (by decide))
    tag pair zero
  refine .ofProofs out ?_
  have f : Pf (.bot :: Γ) .bot 0 := get List.mem_cons_self
  have z := satDepth (s 2) (s 3) a σ
  apply (extra ((sat (s 2) (s 3) a σ).imp .bot) f).impI.classical.impI.enlarge
  · simp only [price,depth,K,z]; decide
  · decide

theorem atImp (A : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (num : Pf Γ (number a) 0) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (tag : Pf Γ (numeralF t 7) 0) (pair : Pf Γ (pairF t b a) 0)
    (sub : Pf Γ (pairF x y b) 0)
    (hs : depth p ≤ 1024) (ht : depth q ≤ 1024)
    (child₁ : Bi Γ (sat (s 2) (s 3) x σ) p K d)
    (child₂ : Bi Γ (sat (s 2) (s 3) y σ) q K e) :
    Bi Γ (sat (s 2) (s 3) a σ) (p.imp q) K (max (2^233+24) (max d e+7)+6) := by
  let lhs := (sat (s 2) (s 3) x σ).imp (sat (s 2) (s 3) y σ)
  have u : Pf Γ (law (sat (s 2) (s 3) a σ) lhs) (2^233) :=
    Gate.binary 7 (by decide) A.basis A.ground (pad live (by decide)) (pad num (by decide))
      (pad nx (by decide)) (pad ny (by decide)) tag pair sub
  have small : depth lhs ≤ 2000 := by rw [depth,satDepth,satDepth];decide
  have pv : depth (sat (s 2) (s 3) a σ) ≤ 2000 := by rw [satDepth];decide
  exact bridge (toBi u pv small) (child₁.imp child₂) pv small (by rw [depth];omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
