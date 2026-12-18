import Q5Bounds.Q5.Lower.Frontend.CodeLinkLanguage
import Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
import Q5Bounds.Q5.Lower.Frontend.CodeLinkRequest
import Q5Bounds.Q5.Lower.Frontend.CodeSearchSite

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line (read read_rename)
open SetArithmetic (two three two_map three_map)
open VonNeumannArithmetic (andF ex)

private theorem combineRead {F : Ctx} {r : Nat} (v : Fin r → Raw F)
    (a b i j s ind out refl trans data last : HF.Formula r) :
    Convert (read (combine andF a b i j s ind out refl trans data last) v)
      (combine Formula.conj (read a v) (read b v) (read i v) (read j v)
        (read s v) (read ind v) (read out v) (read refl v) (read trans v)
        (read data v) (read last v)) 10 := by
  have join {m n : Nat} {A B : HF.Formula r} {P Q : Form F}
      (h : Convert (read A v) P m) (g : Convert (read B v) Q n) :
      Convert (read (andF A B) v) (P.conj Q) (m+n+1) := h.join g
  have laws := join (Convert.same (read ind v)) (join (Convert.same (read out v))
    (join (Convert.same (read refl v)) (join (Convert.same (read trans v))
      (Convert.same (read data v)))))
  exact join (Convert.same (read a v)) (join (Convert.same (read b v))
    (join (Convert.same (read i v)) (join (Convert.same (read j v))
      (join (Convert.same (read s v)) (join laws (Convert.same (read last v)))))))

private def actual := args field (name z)

theorem fieldsAgree : Convert (read testsF actual) testsAt 10 := by
  have base : actual ∘ fixedFields Fin.castSucc = fixed :=
    funext fun j => Fin.snoc_castSucc (α := fun _ => Raw Env) (name z) field ⟨j.val,by omega⟩
  have row : actual ∘ rowFields Fin.castSucc = η := by
    funext j
    repeat' first | rfl | exact Fin.elim0 j |
      refine Fin.cases ?_ ?_ j <;> clear j <;> try intro j
  unfold testsF
  apply (fun {p q : Form Env} (h : Convert p q 10) (eq : q = testsAt) =>
    show Convert p testsAt 10 from eq ▸ h) (combineRead actual _ _ _ _ _ _ _ _ _ _ _)
  simp only [read_rename,base,row,two_map,three_map]
  rfl

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
