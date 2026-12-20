import TimeTravelZF.CertificateControllerRead

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template (Row HistoryRow Ambient)
open FamilyCode (inner ready grade moving physical pages checks)
variable (z : Fields) (k : Nat)

def lastAmbient : Ambient hypotheses (.unary .succ width) :=
  let v := Maximal.finalOk (language k) (z.priceOk k .zero .zero) (z.propertyOk k .zero .zero)
  ((ambient k).push (exOk v)).outer.push v

def localForm (A : Formula 29) := Pattern.form (Layout.slotsFor k z.input) A
def localOk (A : Formula 29) :
    Proof hypotheses (well (inner width) (z.localForm k A)) :=
  Pattern.formProof (Layout.slotsOk k (RootCode.rootOk _ _)) A

def archive := FamilyCode.archive k z.input (RootCode.gate z.test) ClaimCode.generator
def credit := FamilyCode.credit (Layout.slotsFor k z.input) (RootCode.gate z.test)
def journal := RootCode.record (inner width) z.log

def archiveOk : Proof hypotheses (well (inner width) (z.archive k)) :=
  FamilyCode.loggedOk (Layout.slotsOk k (RootCode.rootOk _ _)) (RootCode.gateOk _)
    (AnswerCode.answerSafe ClaimCode.safe _ _)

def creditOk : Proof hypotheses (well (inner width) (z.credit k)) :=
  FamilyCode.creditOk (Layout.slotsOk k (RootCode.rootOk _ _)) (RootCode.gateOk _)

def front := conj (z.localForm k (ready k)) (conj (z.localForm k (grade k))
  (conj (z.archive k) (conj (z.credit k) (z.localForm k (moving k)))))
def back := conj (conj (z.localForm k (physical k)) (conj z.journal (z.localForm k (pages k))))
  (z.localForm k (checks k))
def contents := conj (z.front k) (z.back k)

def frontOk : Proof hypotheses (well (inner width) (z.front k)) :=
  andOk (z.localOk k _) (andOk (z.localOk k _) (andOk (z.archiveOk k)
    (andOk (z.creditOk k) (z.localOk k _))))
def backOk : Proof hypotheses (well (inner width) (z.back k)) :=
  andOk (andOk (z.localOk k _) (andOk (RootCode.recordOk _ _) (z.localOk k _))) (z.localOk k _)
def contentsOk : Proof hypotheses (well (inner width) (z.contents k)) :=
  andOk (z.frontOk k) (z.backOk k)

def denied := Assembly.neg (Template.Root.rawFurther k width z.symbol (language k) (z.property k))
def deniedOk : Proof hypotheses (well (.unary .succ width) (z.denied k)) :=
  negOk (Template.Root.rawFurtherOk k width z.symbol (language k) (z.propertyOk k .zero .zero))

def withDenial := (z.lastAmbient k).push (z.deniedOk k)
def withSaved := (z.withDenial k).push (exOk (z.contentsOk k))
def opened := (z.withSaved k).outer.push (z.contentsOk k)
def OpenCase := HistoryRow (language k) hypotheses (inner width) ((z.opened k).tail 0) bottom

def closeReturn (h : z.OpenCase k) : z.ReturnCase k := by
  let r := HistoryRow.denyExists (L := language k) (z.withDenial k) (z.contentsOk k) h
  exact (r.discharge.apply ((z.noDeparture k).history (language k))).apply
    ((z.saved k).history (language k))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
