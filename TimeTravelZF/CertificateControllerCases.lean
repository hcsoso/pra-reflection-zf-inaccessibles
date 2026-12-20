import TimeTravelZF.CertificateHistoryDeny

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template (Row HistoryRow)
variable (z : Fields) (k : Nat) {c : Term 2}

def initialOk (r : Proof hypotheses (well (.unary .succ width) c)) :
    Proof hypotheses (well width (z.initial k c)) :=
  exOk (andOk r (andOk (Template.Root.rawOk k width z.symbol 0 (language k).legal)
    (z.propertyOk k .zero .zero)))

def toStart (r : Proof hypotheses (well (.unary .succ width) c)) :
    Row hypotheses width (assumptions k) (arrow (z.initial k c)
      (Maximal.start (language k) (z.price k) (z.property k))) := by
  have u := z.initialOk k r
  let G := (ambient k).push u
  have v := z.propertyOk k .zero .zero
  have h := z.priceOk k .zero .zero
  let major := Template.Root.convert k width z.symbol 0 (language k) G r v
    ⟨_,premise (surrounding k) u⟩
  let result := Maximal.projectStart (language k) G h v r major
  exact ⟨_,introArithmetic (surrounding k) u (exOk (Maximal.memberOk (language k) h v)) result.check⟩

def LaunchCase (c : Term 2) := HistoryRow (language k) hypotheses width
  (cons (Assembly.neg (z.initial k c)) (assumptions k)) bottom

def ReturnCase := HistoryRow (language k) hypotheses (.unary .succ width) (z.lastScope k) bottom

def startProof (r : Proof hypotheses (well (.unary .succ width) c)) (launch : z.LaunchCase k c) :
    HistoryRow (language k) hypotheses width (assumptions k)
      (Maximal.start (language k) (z.price k) (z.property k)) :=
  ((z.toStart k r).history (language k)).apply
    (HistoryRow.byContradiction (surrounding k) (z.initialOk k r) launch)

def escapeProof (back : z.ReturnCase k) :
    HistoryRow (language k) hypotheses width (assumptions k)
      (Assembly.neg (Maximal.maximal (language k) (z.price k) (z.property k))) :=
  HistoryRow.denyExists (ambient k)
    (Maximal.finalOk (language k) (z.priceOk k .zero .zero) (z.propertyOk k .zero .zero)) back

/-- Both controller refutations may use the history induction rule. -/
def controllerPlan (r : Proof hypotheses (well (.unary .succ width) c))
    (launch : z.LaunchCase k c) (back : z.ReturnCase k) :=
  z.plan k (z.startProof k r launch).code (z.escapeProof k back).code

def fromController (r : Proof hypotheses (well (.unary .succ width) c))
    (launch : z.LaunchCase k c) (back : z.ReturnCase k) :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k))
      (z.controllerPlan k r launch back).generator) :=
  z.checked k _ _ (z.startProof k r launch).check (z.escapeProof k back).check

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
