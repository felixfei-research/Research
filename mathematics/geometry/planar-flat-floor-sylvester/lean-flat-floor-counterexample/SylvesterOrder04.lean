import SylvesterOrderBase
import SylvesterBatch04
namespace Sylvester
set_option maxRecDepth 12000
theorem order04 : certified 26077 31056 batch04 := by
  constructor <;> decide +kernel
theorem len04 : batch04.length = 512 := by decide +kernel
end Sylvester
