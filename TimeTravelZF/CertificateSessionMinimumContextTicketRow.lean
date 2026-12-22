import TimeTravelZF.CertificateSessionMinimumContextTicketSymbol
import TimeTravelZF.CertificateAdmissionApply
import TimeTravelZF.CertificateSessionMinimumSeedScannerBundle
import TimeTravelZF.CertificateSessionMinimumFoldSchema

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row pairMove)
open TreeScan.Travel (pair fst snd)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (leftField rightField)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open Uniform.Fields.SeedScanner.Safe
open SourceProgram.Checked
open MinimumFold (Search)
variable {n m : Nat} {Δ : List (Formula n)} {w g x y a b r c : Term n}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def accepts (x r : Term n) := equals (AllowanceRead.call x r) (Bundle.one n)

def before (w s : Term n) :=
  Formula.conj (envOk w (snd (snd (snd s)))) (.conj (expression w (fst (snd (snd s))))
    (.conj (symbolOk .one (fst s)) (symbolOk .one (fst (snd s)))))

def after (s : Term n) :=
  let r := fst (snd (snd s))
  arrow (accepts (fst (snd s)) r) (accepts (GateCode.insert (fst s) (fst (snd s))) r)

def pre := before (.var (n := 2) 0) (.var 1)

def schema : Row [pre] (.var 0) (snd (snd (snd (.var 1)))) (after (.var 1)) := by
  have v : Proof [pre] pre := .logical (.premise .zero)
  exact (both v.conjLeft v.conjRight.conjLeft v.conjRight.conjRight.conjLeft
    v.conjRight.conjRight.conjRight).2

theorem subAccepts (σ : Fin n → Term m) (x r : Term n) :
    (accepts x r).subst σ = accepts (x.subst σ) (r.subst σ) := by
  simp only [accepts,equals,AllowanceRead.call,AllowanceRead.input,appCode,cons,Term.subst_binary,
    Term.subst_zero,Term.subst_one,numberSubst,Bundle.subOne]

theorem subAfter (σ : Fin n → Term m) (x : Term n) :
    (after x).subst σ = after (x.subst σ) := by
  simp only [after,arrow,subAccepts,GateCode.insert,GateCode.select,GateCode.less,GateCode.threeArgs,
    GateCode.app,cons,fst,snd,Term.subst_binary,Term.subst_unary,numberSubst]

def move (ex : Proof Δ (.eq x y)) (er : Proof Δ (.eq a b)) :
    Proof Δ (.eq (accepts x a) (accepts y b)) :=
  pairMove 1 (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode ex (mapTwo .nodeCode er (.refl _))))) (.refl _)

def acceptsOk (hx : Proof Δ (symbolOk .one x)) (hr : Proof Δ (expression w r)) :
    Proof Δ (well w (accepts x r)) :=
  equalsOk (applicationOk hx (consArgs hr (nilArgs w)))
    (Pattern.exprProof _ (fun j => Fin.elim0 j) .one)

def pushRow (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (hx : Proof Δ (symbolOk .one x)) (hy : Proof Δ (symbolOk .one y))
    (old : Row Δ w g (accepts y r)) :
    Row Δ w g (accepts (GateCode.insert x y) r) := by
  let s := pair x (pair y (pair r g))
  have e : Proof Δ (.eq s (pair x (pair y (pair r g)))) := .refl _
  have ex := leftField e
  have ey := leftField (rightField e)
  have er := leftField (rightField (rightField e))
  have eg := rightField (rightField (rightField e))
  let σ := Scan.slots w s
  have h : Proof Δ (pre.subst σ) := by
    simp only [pre,before,envOk,symbolOk,expression,fst,snd,Formula.subst,
      Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
    exact .conjIntro ((mapTwo Context.valid eg (.refl w)).eqTrans ctx)
      (.conjIntro ((mapTwo Expression.valid er (.refl w)).eqTrans hr)
        (.conjIntro ((mapTwo Symbol.valid ex (.refl _)).eqTrans hx)
          ((mapTwo Symbol.valid ey (.refl _)).eqTrans hy)))
  have p := schema.runAt σ h
  simp only [subAfter,snd,Term.subst_unary,Term.subst] at p
  have pick := Search.selectMap 1 ex (.refl (.numeral (program (constNat 1 1)))) ey
  have eq := pairMove 3 (move ey er) (move pick er)
  have rule := p.eqTrans (mapTwo .nodeCode (.refl w) (mapTwo .nodeCode eg eq))
  have ok := JournalCode.selectOk 1 hx (fixedSymbol (constNat 1 1)) hy
  exact ⟨_,applyRow ctx (acceptsOk ok hr) rule old.check⟩

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify.Ticket
