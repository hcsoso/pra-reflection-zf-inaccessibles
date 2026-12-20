import TimeTravelZF.CertificateControllerCases

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Maximal (existsCode)
variable {n : Nat} {Δ : List (Formula n)} {w g a b c : Term n}
variable {L : Language}

/-- At depth zero use the precise context expected by the generalization checker. -/
def Ambient.rebase (G : Ambient Δ w) (e : Proof Δ (.eq g (G.tail 0))) : Ambient Δ w where
  tail
    | 0 => g
    | d+1 => G.tail (d+1)
  valid
    | 0 => (mapTwo Context.valid e (.refl _)).eqTrans (G.valid 0)
    | d+1 => G.valid (d+1)
  shift
    | 0 => (mapOne Shift.liftContext e).eqTrans (G.shift 0)
    | d+1 => G.shift (d+1)

def Ambient.outer (G : Ambient Δ w) : Ambient Δ (.unary .succ w) :=
  G.up.rebase (G.shift 0)

def HistoryRow.eliminate (G : Ambient Δ w) (ok : Proof Δ (well (.unary .succ w) a))
    (e : Proof Δ (.eq (G.tail 0) (cons b g)))
    (major : HistoryRow L Δ w (G.tail 0) (existsCode a))
    (minor : HistoryRow L Δ (.unary .succ w) (cons a (outerCtx (G.tail 0))) bottom) :
    HistoryRow L Δ w (G.tail 0) bottom := by
  let no := ((contradictAll G ok).history L).discharge.apply major
  have ctx := (mapTwo Context.valid e.symmEq (.refl _)).eqTrans (G.valid 0)
  let all := HistoryRow.general ctx (minor.discharge.context (mapOne Shift.liftContext e))
  exact no.apply (all.context e.symmEq)

def Row.left (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w a))
    (h : Row Δ w g (conj a b)) : Row Δ w g a := ⟨_,leftRow ctx ok h.check⟩
def Row.right (ctx : Proof Δ (envOk w g)) (ok : Proof Δ (well w b))
    (h : Row Δ w g (conj a b)) : Row Δ w g b := ⟨_,rightRow ctx ok h.check⟩

end TimeTravelZF.Arithmetic.Certificate.Template
