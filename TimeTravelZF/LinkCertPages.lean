import TimeTravelZF.LinkCertRelink

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
theorem riseView (s u : Term n) : rise (view s u) = view (rise s) (rise u) := by
  simp only [view,pair,fst,rise,Term.rename_binary,Term.rename_unary]

theorem riseMid (N s x k : Term n) :
    rise (Birth.mid N s x k) = Birth.mid (rise N) (rise s) (rise x) (rise k) := by
  have prep : rise (.app Birth.Code.prepare (Birth.args N s x k)) =
      Term.app Birth.Code.prepare (Birth.args (rise N) (rise s) (rise x) (rise k)) := by
    unfold rise
    rw [Term.rename]
    congr 1
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) j
    · rfl
    · rfl
    · change Term.rename Fin.succ (pair x k) = _
      simp only [Birth.args,input,pair,Fin.cases_succ,Fin.cases_zero,Term.rename_binary]
  unfold rise at prep
  simp only [Birth.mid,pair,rise,Term.rename_binary,Term.rename_ternary,prep]

theorem riseOutput (N s x k : Term n) :
    rise (Birth.output N s x k) = Birth.output (rise N) (rise s) (rise x) (rise k) := by
  have e := riseMid N s x k
  unfold rise at e
  simp only [Birth.output,Birth.loop,rise,Term.rename_ternary,e]

theorem risePage (N s g : Term n) :
    rise (Exit.page N s g) = Exit.page (rise N) (rise s) (rise g) := by
  have e := riseMid N s (index s g) (Birth.lengthTwo .zero)
  unfold rise at e
  simp only [Exit.page,snd,Birth.roof,Birth.born,Exit.start,Birth.prior,Birth.loop,rise,
    Term.rename_unary,Term.rename_ternary,e,Term.rename_zero]
  simp only [index,Birth.lengthTwo,Term.rename_binary,Term.rename_unary,Term.rename_zero]

theorem riseResult (s a d u v j z : Term n) :
    rise (result s a d u v j z) = result (rise s) (rise a) (rise d) (rise u) (rise v) (rise j) (rise z) := by
  simp only [result,Travel.fields,pair,fst,snd,rise,Term.rename_binary,Term.rename_unary,Term.rename_ternary]

def captureLink (N s g : Term n) :
    Archive.Link (rise N) (rise s) (rise (view (Exit.dst N s g) (Exit.page N s g))) := by
  unfold Exit.dst
  rw [riseView,risePage,riseOutput]
  simp only [index,rise,Term.rename_binary,Term.numeral,Term.rename_unary,Term.rename_zero]
  exact Archive.capture _ _ _

def drawLink (N s u x k : Term n) :
    Archive.Link (rise N) (rise (view s u)) (rise (view (Birth.output N s x k) u)) := by
  rw [riseView,riseView,riseOutput]
  exact Archive.draw _ _ _ _ _

def tripLink (N s u a d w r j z : Term n) :
    Archive.Link (rise N) (rise (view s u)) (rise (view (result s a d w r j z) u)) := by
  rw [riseView,riseView,riseResult]
  exact Archive.trip _ _ _ _ _ _ _ _ _

def resumeLink (N s a d u v j z : Term n) :
    Archive.Link (rise N) (rise (view s u)) (rise (result s a d u v j z)) := by
  rw [riseView,riseResult]
  exact Archive.resume _ _ _ _ _ _ _ _
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
