import SylvesterOrderBase
import SylvesterBatch11
namespace Sylvester
set_option maxRecDepth 12000
theorem order11 : certified 113832 130456 batch11 := by
  constructor <;> decide +kernel
theorem len11 : batch11.length = 512 := by decide +kernel
end Sylvester
